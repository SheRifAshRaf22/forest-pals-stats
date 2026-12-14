/* qc.js — on-device video QC for the Forest Pals / Untold Secrets review pipeline.
   Everything runs in the browser: the file is read in slices from disk, decoded with
   WebCodecs through Mediabunny, and never uploaded anywhere. */
import {
  Input, ALL_FORMATS, BlobSource,
  VideoSampleSink, AudioSampleSink,
  Output, Mp4OutputFormat, StreamTarget, BufferTarget, Conversion,
} from './qc-mediabunny.js';

const $ = (id) => document.getElementById(id);
const GW = 128, GH = 72;         // luma grid
const SW = 32, SH = 18;          // signature grid
const TW = 128, TH = 72;         // still signature grid (same resolution as the luma grid)
const FROZEN_DIFF = 0.25;        // mean abs luma delta that counts as "identical" between frames
const FREEZE_CUM = 0.8;          // a run whose first and last frame differ by more than this moved (drift, not freeze)
const BLACK_MEAN = 12;           // a black frame: mean luma under this ...
const BLACK_MAX = 30;            // ... and not one grid cell brighter than this
const CUT_DIFF = 6;              // a mean luma jump this big between frames is a cut
const FREEZE_MIN = 1.0;           // a hold shorter than a second inside a moving shot is a beat, not a defect
const FREEZE_SAME = 0.90;        // the hold must show the same scene as half a second earlier              // a mean luma jump this big between frames is a cut
const DUP_NCC = 0.985;           // same picture: tone correlation ...
const DUP_HAM = 10;              // ... plus a gradient hash within this many bits

const state = {
  files: [], file: null, logo: null, result: null, running: false, cancelled: false,
  parts: null, input: null, fps: 25, duration: 0, activeTab: 'repeats',
};

/* ---------------------------------------------------------------- helpers */
const fmtTime = (s) => {
  if (!isFinite(s)) return '—';
  const m = Math.floor(s / 60), sec = s - m * 60;
  return `${m}:${sec.toFixed(2).padStart(5, '0')}`;
};
const fmtBytes = (b) => {
  if (b > 1e9) return (b / 1e9).toFixed(2) + ' جيجا';
  if (b > 1e6) return (b / 1e6).toFixed(1) + ' ميجا';
  return Math.round(b / 1e3) + ' كيلو';
};
const pct = (v) => Math.max(0, Math.min(100, v));

function fail(msg, extra) {
  const box = $('error');
  box.classList.remove('hidden');
  box.innerHTML = `<b>${msg}</b>` + (extra ? `<br>${extra}` : '');
  box.scrollIntoView({ behavior: 'smooth', block: 'center' });
}
function clearFail() { $('error').classList.add('hidden'); $('error').innerHTML = ''; }

/* ---------------------------------------------------------------- frame maths */
function makeReader() {
  const canvas = new OffscreenCanvas(GW, GH);
  const ctx = canvas.getContext('2d', { alpha: false, willReadFrequently: true });
  const stillCanvas = new OffscreenCanvas(TW, TH);
  const stillCtx = stillCanvas.getContext('2d', { alpha: false, willReadFrequently: true });
  const sig32 = new Float32Array(SW * SH);
  const acc32 = new Float64Array(SW * SH);
  const cnt32 = new Uint16Array(SW * SH);
  const idx32 = new Uint16Array(GW * GH);
  for (let y = 0; y < GH; y++) {
    const row = ((y * SH / GH) | 0) * SW;
    for (let x = 0; x < GW; x++) idx32[y * GW + x] = row + ((x * SW / GW) | 0);
  }
  return {
    canvas, ctx, sig32, idx32,
    read() {
      const d = ctx.getImageData(0, 0, GW, GH).data;
      acc32.fill(0); cnt32.fill(0);
      let sum = 0, sumSq = 0, sr = 0, sg = 0, sb = 0;
      const idx = idx32;
      for (let p = 0, i = 0; i < idx.length; i++, p += 4) {
        const r = d[p], g = d[p + 1], b = d[p + 2];
        const l = 0.299 * r + 0.587 * g + 0.114 * b;
        sum += l; sumSq += l * l; sr += r; sg += g; sb += b;
        const a = idx[i];
        acc32[a] += l; cnt32[a]++;
      }
      for (let i = 0; i < SW * SH; i++) sig32[i] = acc32[i] / cnt32[i];
      let mx = 0;
      for (let i = 0; i < SW * SH; i++) if (sig32[i] > mx) mx = sig32[i];
      const n = idx.length;
      const mean = sum / n;
      return { luma: mean, mx, r: sr / n, g: sg / n, b: sb / n, std: Math.sqrt(Math.max(0, sumSq / n - mean * mean)) };
    },
    readStill() {
      const d = stillCtx.getImageData(0, 0, TW, TH).data;
      const out = new Float32Array(TW * TH);
      for (let p = 0, i = 0; i < out.length; i++, p += 4) out[i] = 0.299 * d[p] + 0.587 * d[p + 1] + 0.114 * d[p + 2];
      return out;
    },
    drawStill(sample) { sample.draw(stillCtx, 0, 0, TW, TH); },
  };
}

function dhash(sig32) {
  // 9x8 sample grid -> 64 bits, horizontal gradient
  let h1 = 0, h2 = 0, bit = 0;
  for (let j = 0; j < 8; j++) {
    const y = Math.round(j * (SH - 1) / 7);
    for (let i = 0; i < 8; i++) {
      const x0 = Math.round(i * (SW - 1) / 8), x1 = Math.round((i + 1) * (SW - 1) / 8);
      const v = sig32[y * SW + x0] > sig32[y * SW + x1] ? 1 : 0;
      if (bit < 32) h1 = (h1 << 1) | v; else h2 = (h2 << 1) | v;
      bit++;
    }
  }
  return [h1 | 0, h2 | 0];
}
function hamming(a, b) {
  let x = (a[0] ^ b[0]) >>> 0, y = (a[1] ^ b[1]) >>> 0, c = 0;
  while (x) { x &= x - 1; c++; }
  while (y) { y &= y - 1; c++; }
  return c;
}
function meanAbsDiff(a, b) {
  let s = 0;
  for (let i = 0; i < a.length; i++) s += Math.abs(a[i] - b[i]);
  return s / a.length;
}
function ncc(a, b) {
  const n = a.length;
  let ma = 0, mb = 0;
  for (let i = 0; i < n; i++) { ma += a[i]; mb += b[i]; }
  ma /= n; mb /= n;
  let num = 0, da = 0, db = 0;
  for (let i = 0; i < n; i++) {
    const x = a[i] - ma, y = b[i] - mb;
    num += x * y; da += x * x; db += y * y;
  }
  return (da > 1e-6 && db > 1e-6) ? num / Math.sqrt(da * db) : 0;
}

/* ---------------------------------------------------------------- analysis */
/* One file = one part. A film split into parts (e.g. the master cut into pieces that
   fit a transfer limit) is scanned part by part and stitched on a single timeline, so
   the detectors still see one film. Each part is read in slices from disk by
   BlobSource: the file is never held in memory. */
async function scanPart(file, offset, index, count, logoBitmap, onProgress, barAcc) {
  const input = new Input({ formats: ALL_FORMATS, source: new BlobSource(file) });
  if (!await input.canRead()) throw Object.assign(new Error('FORMAT'), { code: 'FORMAT' });

  const mime = await input.getMimeType().catch(() => '');
  const duration = await input.computeDuration();
  const vTrack = await input.getPrimaryVideoTrack();
  if (!vTrack) throw Object.assign(new Error('NOVIDEO'), { code: 'NOVIDEO' });
  const canDecode = await vTrack.canDecode().catch(() => true);
  if (!canDecode) throw Object.assign(new Error('CODEC'), { code: 'CODEC' });

  const width = await vTrack.getDisplayWidth();
  const height = await vTrack.getDisplayHeight();
  const rotation = await vTrack.getRotation().catch(() => 0);
  const codec = (await vTrack.getCodecParameterString().catch(() => '')) || '';
  const stats = await vTrack.computePacketStats(400).catch(() => null);
  const fps = stats && stats.averagePacketRate ? stats.averagePacketRate : 25;
  const vBitrate = stats && stats.averageBitrate ? stats.averageBitrate : null;

  const aTrack = await input.getPrimaryAudioTrack().catch(() => null);
  let audioInfo = null;
  if (aTrack) {
    audioInfo = {
      codec: (await aTrack.getCodecParameterString().catch(() => '')) || '',
      sampleRate: await aTrack.getSampleRate().catch(() => 0),
      channels: await aTrack.getNumberOfChannels().catch(() => 0),
      bitrate: await aTrack.getAverageBitrate().catch(() => null),
    };
  }

  /* ---- video pass ---- */
  const reader = makeReader();
  const sink = new VideoSampleSink(vTrack);
  const frames = [];
  const holds = [];                 // runs of near-identical frames, with first/last signatures
  let prev = null, hold = null, n = 0;
  const ring = [];                 // last ~0.6 s of signatures, to see what the picture was before a hold
  const lastReport = { t: 0 };
  const tPart = performance.now();

  for await (const sample of sink.samples()) {
    if (state.cancelled) { sample.close(); throw Object.assign(new Error('CANCEL'), { code: 'CANCEL' }); }
    try {
      sample.draw(reader.ctx, 0, 0, GW, GH);
      const m = reader.read();
      const sig = Float32Array.from(reader.sig32);
      const hash = dhash(reader.sig32);
      const diff = prev ? meanAbsDiff(sig, prev) : 0;
      const t = offset + sample.timestamp;
      frames.push({
        t, luma: m.luma, mx: m.mx, r: m.r, g: m.g, b: m.b,
        std: m.std, diff, hash, first: prev === null,
      });
      ring.push({ t, sig });
      if (ring.length > 18) ring.shift();
      if (diff < FROZEN_DIFF) {
        if (!hold) {
          // the still itself, at 128x72, for the duplicate check
          reader.drawStill(sample);
          let pre = null;
          for (const e of ring) { if (e.t <= t - 0.5) pre = e.sig; }
          hold = { start: t, sig: reader.readStill(), sig32: sig, pre, std: m.std, n: 0 };
        }
        hold.end = t; hold.endSig32 = sig; hold.n++;
        if (hold.n % 5 === 0) { reader.drawStill(sample); hold.endStill = reader.readStill(); }
      } else if (hold) { holds.push(hold); hold = null; }
      prev = sig;
      n++;
    } finally { sample.close(); }
    if (n % 20 === 0) {
      const now = performance.now();
      if (now - lastReport.t > 120) {
        lastReport.t = now;
        onProgress({ phase: 'video', part: index + 1, parts: count, done: n, total: Math.max(1, Math.round(duration * fps)), t: sample.timestamp });
        await new Promise((r) => setTimeout(r, 0));
      }
    }
  }
  if (hold) holds.push(hold);
  const videoPassMs = performance.now() - tPart;

  /* ---- bars (accumulated across parts) ---- */
  const bars = await detectBars(sink, duration).catch(() => null);
  if (bars && barAcc) {
    barAcc.top += bars.sumTop; barAcc.bottom += bars.sumBottom;
    barAcc.left += bars.sumLeft; barAcc.right += bars.sumRight;
    barAcc.frames += bars.frames; barAcc.votes += bars.votes;
  }

  /* ---- last 11 s: logo + progress bar (last part only) ---- */
  const tail = index === count - 1 ? await inspectTail(sink, duration, logoBitmap, offset) : null;

  /* ---- audio pass ---- */
  onProgress({ phase: 'audio', part: index + 1, parts: count, done: 1, total: 1 });
  let audio = null;
  if (aTrack) audio = await analyzeAudio(aTrack, duration, offset);

  return {
    frames, holds, duration, offset, tail, audio,
    facts: { width, height, rotation, codec, fps, vBitrate, mime, audio: audioInfo, frames: frames.length, partSeconds: +(videoPassMs / 1000).toFixed(1) },
    track: vTrack, input,
  };
}

async function analyze(files, logoBitmap, onProgress) {
  const t0 = performance.now();
  const list = (Array.isArray(files) ? files : [files]).filter(Boolean);
  const barAcc = { top: 0, bottom: 0, left: 0, right: 0, frames: 0, votes: 0 };
  const parts = [];
  let offset = 0;
  for (let i = 0; i < list.length; i++) {
    const p = await scanPart(list[i], offset, i, list.length, logoBitmap, onProgress, barAcc);
    parts.push(p);
    offset += p.duration;
  }
  onProgress({ phase: 'post', done: 1, total: 3 });

  const frames = [].concat(...parts.map((p) => p.frames));
  const holds = [].concat(...parts.map((p) => p.holds));
  const first = parts[0].facts;
  const duration = offset;
  const fps = first.fps;
  const size = list.reduce((a, f) => a + f.size, 0);
  state.duration = duration;
  state.fps = fps;
  state.parts = parts;

  /* ---- shots: a cut is a big hash change, a big luma jump, or a part boundary ---- */
  const shot = new Int32Array(frames.length);
  const isCut = new Uint8Array(frames.length);
  const cutSeconds = new Set();
  let sid = 0;
  for (let i = 1; i < frames.length; i++) {
    // a cut needs a real change in the picture: a hash flip on a nearly identical frame
    // (re-encode noise on a flat image) is not a cut
    if (frames[i].first || frames[i].diff > 10 || (hamming(frames[i - 1].hash, frames[i].hash) > 22 && frames[i].diff > 1.5)) {
      sid++;
      isCut[i] = 1;
      cutSeconds.add(Math.floor(frames[i].t));
    }
    shot[i] = sid;
  }

  /* ---- frozen vs held still ----
     A held still (a card, a photo under a slow drift) is normal in these episodes.
     A freeze is the picture stopping inside a shot that is otherwise moving: the run
     must be pixel-identical end to end AND have motion in the same shot on both sides. */
  const frozen = [], staticHolds = [];
  for (const r of holds) {
    const dur = r.end - r.start;
    if (dur < FREEZE_MIN) continue;
    // compare the still at 128x72, not the coarse grid: a drift of a few pixels per second
    // is invisible on a 32x18 grid and would read as a freeze
    const cum = r.endStill ? meanAbsDiff(r.sig, r.endStill) : (r.endSig32 ? meanAbsDiff(r.sig32, r.endSig32) : 0);
    if (cum >= FREEZE_CUM) { staticHolds.push(r); continue; }   // the picture moved: a drift, not a freeze
    const i0 = frames.findIndex((f) => f.t >= r.start - 1e-6);
    const i1 = frames.findIndex((f) => f.t > r.end + 1e-6);
    if (i0 < 0) { staticHolds.push(r); continue; }
    // A card or a photo arrives on a cut; a freeze is the picture stopping while the
    // shot carries on, so neither edge of the run is a cut.
    const sameScene = r.pre ? ncc(r.sig32, r.pre) : 1;
    const cutIn = frames[i0].diff > CUT_DIFF;
    const cutOut = i1 < 0 ? true : frames[i1].diff > CUT_DIFF;
    // "the shot was moving on both sides": a slow drift adds up over half a second even
    // when each single frame barely changes, so sum the frame-to-frame change
    const before = !cutIn && frames.slice(Math.max(0, i0 - 40), i0).reduce((a, f) => a + f.diff, 0) > 3;
    const after = !cutOut && i1 >= 0 && frames.slice(i1, i1 + 40).reduce((a, f) => a + f.diff, 0) > 3;
    const continues = sameScene >= FREEZE_SAME;
    const darkRun = frames.filter((f) => f.t >= r.start - 1e-6 && f.t <= r.end + 1e-6).every((f) => f.luma < BLACK_MEAN && f.mx < BLACK_MAX);
    if (darkRun) continue;
    if (dur <= 8 && before && after && continues) frozen.push(r); else staticHolds.push(r);
  }
  const stills = holds.filter((h) => (h.end - h.start) >= 1.0 && h.std > 6);

  /* ---- black frames: nothing visible anywhere in the frame ----
     A dark card (a logo, a caption on near-black) has a low mean but still carries
     bright pixels; only a frame with no bright cell at all counts as black. */
  const runsOf = (pred, minLen) => {
    const out = []; let cur = null;
    for (const f of frames) {
      if (pred(f)) { if (!cur) cur = { start: f.t, end: f.t, n: 1 }; else { cur.end = f.t; cur.n++; } }
      else if (cur) { if (cur.end - cur.start >= minLen) out.push(cur); cur = null; }
    }
    if (cur && cur.end - cur.start >= minLen) out.push(cur);
    return out;
  };
  const black = runsOf((f) => f.luma < BLACK_MEAN && f.mx < BLACK_MAX, 0.4);

  /* ---- letterbox / pillarbox ---- */
  const bars = finalizeBars(barAcc);

  /* ---- level / colour steps (per second) ---- */
  const steps = [];
  const secs = [];
  for (const f of frames) {
    const s = Math.floor(f.t);
    if (!secs[s]) secs[s] = { luma: 0, r: 0, g: 0, b: 0, n: 0 };
    const q = secs[s]; q.luma += f.luma; q.r += f.r; q.g += f.g; q.b += f.b; q.n++;
  }
  for (let s = 1; s < secs.length; s++) {
    const a = secs[s - 1], b = secs[s];
    if (!a || !b || !a.n || !b.n) continue;
    const dl = b.luma / b.n - a.luma / a.n;
    const dc = Math.max(
      Math.abs(b.r / b.n - a.r / a.n),
      Math.abs(b.g / b.n - a.g / a.n),
      Math.abs(b.b / b.n - a.b / a.n),
    );
    if (cutSeconds.has(s) || cutSeconds.has(s - 1)) continue;
    if (Math.abs(dl) > 15 || dc > 22) steps.push({ t: s, dLuma: dl, dColor: dc });
  }

  /* ---- repeats: one picture used again in another shot ---- */
  const repeats = findRepeats(frames, fps, shot, stills);

  const tail = parts[parts.length - 1].tail;
  const audio = mergeAudio(parts.map((p) => p.audio).filter(Boolean), duration, fps);

  onProgress({ phase: 'post', done: 3, total: 3 });
  const elapsed = (performance.now() - t0) / 1000;
  return {
    facts: {
      width: first.width, height: first.height, rotation: first.rotation, codec: first.codec,
      fps, vBitrate: first.vBitrate, mime: first.mime, duration, size,
      audio: first.audio, frames: frames.length, parts: parts.length,
      partBytes: list.map((f) => f.size),
      videoPassSeconds: +parts.reduce((a, p) => a + p.facts.partSeconds, 0).toFixed(1),
      totalSeconds: +elapsed.toFixed(1),
    },
    frozen, staticHolds, black, bars, steps, repeats, tail, audio, stills: stills.length,
  };
}

function finalizeBars(acc) {
  if (!acc.frames) return null;
  const avg = (v) => Math.round((v / acc.frames) * (1080 / 180) * 10) / 10;
  const out = { top: avg(acc.top), bottom: avg(acc.bottom), left: avg(acc.left), right: avg(acc.right), coverage: acc.votes / acc.frames };
  const hasBars = (out.top + out.bottom > 8 || out.left + out.right > 8) && out.coverage > 0.5;
  return hasBars ? out : { ...out, none: true };
}

async function detectBars(sink, duration) {
  const canvas = new OffscreenCanvas(320, 180);
  const ctx = canvas.getContext('2d', { alpha: false, willReadFrequently: true });
  const times = [];
  for (let t = 1; t < duration - 1; t += Math.max(5, duration / 24)) times.push(t);
  const res = { sumTop: 0, sumBottom: 0, sumLeft: 0, sumRight: 0, frames: 0, votes: 0 };
  for await (const s of sink.samplesAtTimestamps(times)) {
    if (!s) continue;
    try {
      s.draw(ctx, 0, 0, 320, 180);
      const d = ctx.getImageData(0, 0, 320, 180).data;
      const rowDark = (y) => {
        let m = 0;
        for (let x = 0; x < 320; x++) { const p = (y * 320 + x) * 4; m = Math.max(m, 0.299 * d[p] + 0.587 * d[p + 1] + 0.114 * d[p + 2]); }
        return m < 24;
      };
      const colDark = (x) => {
        let m = 0;
        for (let y = 0; y < 180; y++) { const p = (y * 320 + x) * 4; m = Math.max(m, 0.299 * d[p] + 0.587 * d[p + 1] + 0.114 * d[p + 2]); }
        return m < 24;
      };
      let top = 0; while (top < 60 && rowDark(top)) top++;
      let bottom = 0; while (bottom < 60 && rowDark(179 - bottom)) bottom++;
      let left = 0; while (left < 100 && colDark(left)) left++;
      let right = 0; while (right < 100 && colDark(319 - right)) right++;
      res.sumTop += top; res.sumBottom += bottom; res.sumLeft += left; res.sumRight += right; res.frames++;
      if (top + bottom > 6 || left + right > 6) res.votes++;
    } finally { s.close(); }
  }
  return res;
}

/* ---------------------------------------------------------------- repeats */
function downsample(sig, W, H, ow, oh) {
  const out = new Float32Array(ow * oh);
  const bw = W / ow, bh = H / oh;
  for (let y = 0; y < oh; y++) {
    const y0 = Math.floor(y * bh), y1 = Math.min(H, Math.max(y0 + 1, Math.ceil((y + 1) * bh)));
    for (let x = 0; x < ow; x++) {
      const x0 = Math.floor(x * bw), x1 = Math.min(W, Math.max(x0 + 1, Math.ceil((x + 1) * bw)));
      let s = 0, c = 0;
      for (let yy = y0; yy < y1; yy++) for (let xx = x0; xx < x1; xx++) { s += sig[yy * W + xx]; c++; }
      out[y * ow + x] = c ? s / c : 0;
    }
  }
  return out;
}
function cropSig(sig, W, H, frac) {
  const cw = Math.round(W * frac), ch = Math.round(H * frac);
  const x0 = Math.round((W - cw) / 2), y0 = Math.round((H - ch) / 2);
  const out = new Float32Array(cw * ch);
  for (let y = 0; y < ch; y++) for (let x = 0; x < cw; x++) out[y * cw + x] = sig[(y0 + y) * W + x0 + x];
  return { sig: out, w: cw, h: ch };
}
function dhashGrid(sig, W, H) {
  // 9x8 gradient grid -> 64 bits, on whatever grid it is given
  let h1 = 0, h2 = 0, bit = 0;
  for (let j = 0; j < 8; j++) {
    const y = Math.round(j * (H - 1) / 7);
    for (let i = 0; i < 8; i++) {
      const x0 = Math.round(i * (W - 1) / 8), x1 = Math.round((i + 1) * (W - 1) / 8);
      const v = sig[y * W + x0] > sig[y * W + x1] ? 1 : 0;
      if (bit < 32) h1 = (h1 << 1) | v; else h2 = (h2 << 1) | v;
      bit++;
    }
  }
  return [h1 | 0, h2 | 0];
}
function stillFeature(sig) {
  // 32x18 tone grid + a 64-bit gradient hash, full frame and centre crop
  const full = downsample(sig, TW, TH, 32, 18);
  const c = cropSig(sig, TW, TH, 0.7);
  const cropped = downsample(c.sig, c.w, c.h, 32, 18);
  return {
    full, cropped,
    dhFull: dhashGrid(sig, TW, TH),
    dhCrop: dhashGrid(c.sig, c.w, c.h),
  };
}
function findRepeats(frames, fps, shot, stills) {
  const groups = [];
  if (!stills || stills.length < 2) return [];
  const reps = stills
    .map((st) => {
      const i = frames.findIndex((f) => f.t >= st.start - 1e-6);
      return { st, shot: i >= 0 ? shot[i] : -1, feat: st.sig ? stillFeature(st.sig) : null };
    })
    .filter((r) => r.feat && (r.st.end - r.st.start) >= 1.0 && r.st.std > 6);

  const par = new Int32Array(reps.length).fill(-1);
  const fnd = (i) => { while (par[i] >= 0) i = par[i]; return i; };
  for (let a = 0; a < reps.length; a++) {
    for (let b = a + 1; b < reps.length; b++) {
      if (reps[a].shot === reps[b].shot) continue;
      if (Math.abs(reps[a].st.start - reps[b].st.start) < 3) continue;
      const A = reps[a].feat, B = reps[b].feat;
      const pairs = [
        [A.full, A.dhFull, B.full, B.dhFull],
        [A.cropped, A.dhCrop, B.full, B.dhFull],
        [A.full, A.dhFull, B.cropped, B.dhCrop],
        [A.cropped, A.dhCrop, B.cropped, B.dhCrop],
      ];
      let dup = false;
      for (const [sa, ha, sb, hb] of pairs) {
        if (ncc(sa, sb) >= DUP_NCC && hamming(ha, hb) <= DUP_HAM) { dup = true; break; }
      }
      if (dup) { const ra = fnd(a), rb = fnd(b); if (ra !== rb) par[rb] = ra; }
    }
  }
  const sg = new Map();
  for (let i = 0; i < reps.length; i++) {
    const r = fnd(i);
    const arr = sg.get(r) || [];
    arr.push(reps[i]);
    sg.set(r, arr);
  }
  for (const arr of sg.values()) {
    if (arr.length < 2) continue;
    const w = arr.map((x) => ({ start: +x.st.start.toFixed(2), end: +(x.st.end + 1 / fps).toFixed(2) }))
      .sort((p, q) => p.start - q.start);
    groups.push({ windows: w, kind: 'still' });
  }
  groups.sort((a, b) => b.windows.length - a.windows.length);
  const out = [];
  for (const g of groups) {
    const overlaps = out.some((o) => g.windows.filter((w) => o.windows.some((v) => Math.abs(v.start - w.start) < 1)).length >= Math.min(2, g.windows.length));
    if (!overlaps) out.push({ windows: g.windows, count: g.windows.length, kind: g.kind, thumb: null });
  }
  return out.slice(0, 20);
}

function mergeAudio(list, duration, fps) {
  if (!list.length) return null;
  const BUCKET = 0.1;
  const nb = Math.ceil(duration / BUCKET) + 2;
  const sums = new Float64Array(nb), counts = new Float64Array(nb), peaks = new Float32Array(nb);
  let peak = 0, clipSamples = 0, flatRuns = 0, longestFlat = 0, above1 = 0, sampleRate = 0, channels = 0;
  for (const a of list) {
    const base = Math.round(a.offset / BUCKET);
    for (let i = 0; i < a.sums.length; i++) {
      const j = base + i;
      if (j >= 0 && j < nb) { sums[j] += a.sums[i]; counts[j] += a.counts[i]; if (a.peaks[i] > peaks[j]) peaks[j] = a.peaks[i]; }
    }
    if (a.peak > peak) peak = a.peak;
    clipSamples += a.clipSamples; flatRuns += a.flatRuns; above1 += a.above1;
    if (a.longestFlat > longestFlat) longestFlat = a.longestFlat;
    sampleRate = sampleRate || a.sampleRate; channels = Math.max(channels, a.channels);
  }
  const rms = new Float32Array(nb);
  for (let i = 0; i < nb; i++) rms[i] = counts[i] ? Math.sqrt(sums[i] / counts[i]) : 0;
  const silent = [];
  let run = null;
  for (let i = 0; i < nb; i++) {
    if (counts[i] && rms[i] < 0.003) { if (!run) run = { start: i * BUCKET, end: i * BUCKET }; else run.end = i * BUCKET; }
    else if (run) { if (run.end - run.start >= 1) silent.push(run); run = null; }
  }
  if (run && run.end - run.start >= 1) silent.push(run);
  const perMin = [];
  for (let m = 0; m * 60 < duration; m++) {
    const a0 = Math.floor(m * 60 / BUCKET), b0 = Math.min(nb, Math.floor((m + 1) * 60 / BUCKET));
    let acc = 0, c = 0, pk = 0;
    for (let i = a0; i < b0; i++) { acc += sums[i]; c += counts[i]; if (peaks[i] > pk) pk = peaks[i]; }
    perMin.push({ minute: m, rmsDb: c ? 20 * Math.log10(Math.sqrt(acc / c) + 1e-9) : -Infinity, peak: pk });
  }
  return {
    sampleRate, channels, peak: +peak.toFixed(3), clipSamples, flatRuns, longestFlat, above1,
    peakDb: +(20 * Math.log10(Math.max(1e-9, peak))).toFixed(2),
    silent, perMin,
    meanRmsDb: 20 * Math.log10(Math.sqrt(sums.reduce((a, b) => a + b, 0) / Math.max(1, counts.reduce((a, b) => a + b, 0))) + 1e-9),
  };
}

function windowsFromTimes(times, fps, shot, frames) {
  if (!times.length) return [];
  const sorted = [...times].sort((a, b) => a - b);
  const raw = [];
  let w = { start: sorted[0], end: sorted[0] };
  for (let k = 1; k < sorted.length; k++) {
    if (sorted[k] - w.end <= 0.6) w.end = sorted[k];
    else { raw.push(w); w = { start: sorted[k], end: sorted[k] }; }
  }
  raw.push(w);
  // one window per shot, the longest one
  const best = new Map();
  for (const r of raw) {
    const i = frames.findIndex((f) => f.t >= r.start);
    const sid = i >= 0 ? shot[i] : -1;
    const dur = r.end - r.start;
    const prev = best.get(sid);
    if (!prev || dur > prev.end - prev.start) best.set(sid, r);
  }
  return [...best.values()]
    .filter((r) => r.end - r.start >= 0.8)
    .map((r) => ({ start: +r.start.toFixed(2), end: +(r.end + 1 / fps).toFixed(2) }))
    .sort((a, b) => a.start - b.start);
}

function thumb16(sig, crop = 1) {
  const c = crop < 1 ? cropSig(sig, TW, TH, crop) : { sig, w: TW, h: TH };
  return downsample(c.sig, c.w, c.h, 16, 16);
}

async function inspectTail(sink, duration, logoBitmap, offset = 0) {
  const out = { logo: null, progressBar: null, windowStart: offset + Math.max(0, duration - 11) };
  const times = [];
  const step = 0.2;
  for (let t = out.windowStart; t < duration; t += step) times.push(t);

  const W = 320, H = 180;
  const canvas = new OffscreenCanvas(W, H);
  const ctx = canvas.getContext('2d', { alpha: false, willReadFrequently: true });

  let logoInfo = null;
  if (logoBitmap) {
    logoInfo = prepareLogo(logoBitmap);
  }
  const widths = [];
  let logoHits = 0, logoFrames = 0, best = 0, firstHit = null, lastHit = null;

  for await (const s of sink.samplesAtTimestamps(times)) {
    if (!s) continue;
    try {
      s.draw(ctx, 0, 0, W, H);
      const d = ctx.getImageData(0, 0, W, H).data;
      // progress bar: bottom band, run of bright columns from the left
      const y0 = Math.floor(H * 0.90), y1 = Math.floor(H * 0.965);
      const cols = new Float32Array(W);
      for (let x = 0; x < W; x++) {
        let sum = 0;
        for (let y = y0; y < y1; y++) { const p = (y * W + x) * 4; sum += 0.299 * d[p] + 0.587 * d[p + 1] + 0.114 * d[p + 2]; }
        cols[x] = sum / (y1 - y0);
      }
      const sorted = Array.from(cols).sort((a, b) => a - b);
      const base = sorted[Math.floor(W * 0.5)];
      let run = 0; while (run < W && cols[run] > base + 12) run++;
      widths.push({ t: s.timestamp, w: run / W });

      if (logoInfo) {
        logoFrames++;
        const score = matchLogo(d, W, H, logoInfo);
        if (score > best) best = score;
        if (score >= 0.72) {
          logoHits++;
          if (firstHit === null) firstHit = s.timestamp;
          lastHit = s.timestamp;
        }
      }
    } finally { s.close(); }
  }

  if (logoInfo) {
    out.logo = {
      supplied: true, bestScore: +best.toFixed(3), hits: logoHits, frames: logoFrames,
      first: firstHit, last: lastHit, present: logoHits >= Math.max(3, logoFrames * 0.5),
    };
  } else out.logo = { supplied: false };

  const valid = widths.filter((x) => x.w > 0);
  if (widths.length > 8) {
    const first = widths[0].w, last = widths[widths.length - 1].w;
    const mid = widths[Math.floor(widths.length / 2)].w;
    const grows = last > Math.max(0.45, first * 1.6) && mid > first;
    const steady = widths.filter((x) => x.w > 0.02).length / widths.length;
    out.progressBar = {
      first: +first.toFixed(2), mid: +mid.toFixed(2), last: +last.toFixed(2),
      grows, present: grows && steady > 0.5, samples: widths.length,
    };
  }
  return out;
}

function prepareLogo(bitmap) {
  // grayscale template + a couple of scales, from the supplied logo image
  const base = new OffscreenCanvas(bitmap.width, bitmap.height);
  const bctx = base.getContext('2d', { willReadFrequently: true });
  bctx.drawImage(bitmap, 0, 0);
  const px = bctx.getImageData(0, 0, bitmap.width, bitmap.height).data;
  const gray = new Float32Array(bitmap.width * bitmap.height);
  for (let i = 0, p = 0; i < gray.length; i++, p += 4) gray[i] = 0.299 * px[p] + 0.587 * px[p + 1] + 0.114 * px[p + 2];
  return { w: bitmap.width, h: bitmap.height, gray };
}

function matchLogo(frameRGBA, W, H, logo) {
  // coarse NCC search: scale the logo so its height is ~10% of the frame, stride 3
  const scale = (H * 0.11) / logo.h;
  const lw = Math.max(6, Math.round(logo.w * scale)), lh = Math.max(6, Math.round(logo.h * scale));
  const tpl = new Float32Array(lw * lh);
  for (let y = 0; y < lh; y++) {
    for (let x = 0; x < lw; x++) {
      const sx = Math.min(logo.w - 1, Math.floor((x / lw) * logo.w));
      const sy = Math.min(logo.h - 1, Math.floor((y / lh) * logo.h));
      tpl[y * lw + x] = logo.gray[sy * logo.w + sx];
    }
  }
  const gray = new Float32Array(W * H);
  for (let i = 0, p = 0; i < gray.length; i++, p += 4) gray[i] = 0.299 * frameRGBA[p] + 0.587 * frameRGBA[p + 1] + 0.114 * frameRGBA[p + 2];
  let best = -1;
  for (let y = 0; y + lh <= H; y += 3) {
    for (let x = 0; x + lw <= W; x += 3) {
      let ma = 0, mb = 0;
      for (let j = 0; j < lh; j++) for (let i = 0; i < lw; i++) { ma += tpl[j * lw + i]; mb += gray[(y + j) * W + x + i]; }
      const n = lw * lh; ma /= n; mb /= n;
      let num = 0, da = 0, db = 0;
      for (let j = 0; j < lh; j++) {
        for (let i = 0; i < lw; i++) {
          const a = tpl[j * lw + i] - ma, b = gray[(y + j) * W + x + i] - mb;
          num += a * b; da += a * a; db += b * b;
        }
      }
      const score = (da > 1e-6 && db > 1e-6) ? num / Math.sqrt(da * db) : 0;
      if (score > best) best = score;
    }
  }
  return best;
}

async function analyzeAudio(track, duration, offset) {
  const sink = new AudioSampleSink(track);
  const BUCKET = 0.1;
  const nb = Math.ceil(duration / BUCKET) + 2;
  const sums = new Float64Array(nb), peaks = new Float32Array(nb), counts = new Float64Array(nb);
  let peak = 0, sr = 0, ch = 0, above1 = 0, flatRuns = 0, longestFlat = 0;
  for await (const s of sink.samples()) {
    try {
      sr = s.sampleRate; ch = s.numberOfChannels;
      const n = s.numberOfFrames;
      const b = Math.floor(s.timestamp / BUCKET);
      let sq = 0, pk = 0;
      for (let plane = 0; plane < ch; plane++) {
        const buf = new Float32Array(n);
        s.copyTo(buf, { planeIndex: plane, format: 'f32-planar' });
        let runLen = 0;
        for (let i = 0; i < n; i++) {
          const v = Math.abs(buf[i]);
          if (v > pk) pk = v;
          sq += buf[i] * buf[i];
          if (v > 1.0) above1++;
          if (v >= 0.995) { runLen++; if (runLen > longestFlat) longestFlat = runLen; }
          else { if (runLen >= 3) flatRuns++; runLen = 0; }
        }
        if (runLen >= 3) flatRuns++;
      }
      if (b >= 0 && b < nb) {
        sums[b] += sq; counts[b] += n;
        if (pk > peaks[b]) peaks[b] = pk;
      }
      if (pk > peak) peak = pk;
    } finally { s.close(); }
  }
  return { sums, counts, peaks, offset, sampleRate: sr, channels: ch, peak, above1, flatRuns, longestFlat };
}

/* ---------------------------------------------------------------- rules */
function buildRules(res) {
  const f = res.facts;
  const rules = [];
  const push = (id, name, status, detail, at) => rules.push({ id, name, status, detail, at });

  const hd = f.height >= 1080 && f.width >= 1920;
  const fpsOk = Math.abs(f.fps - 25) < 0.6;
  push('M1', 'الدقة والفريمات', hd && fpsOk ? 'pass' : 'review',
    `<b>${f.width}×${f.height}</b> · <b>${f.fps.toFixed(2)}</b> فريم/ثانية · ${f.codec || f.mime}`);

  push('M2', 'المدة وحجم الملف', 'pass',
    `<b>${fmtTime(f.duration)}</b> · ${fmtBytes(f.size)} · ${f.frames} فريم` +
    (f.parts > 1 ? ` · <b>${f.parts}</b> أجزاء على خط زمني واحد` : ''));

  if (f.audio) {
    const ok = f.audio.sampleRate >= 44100;
    push('M3', 'الصوت', ok ? 'pass' : 'review',
      `${f.audio.codec || '—'} · <b>${f.audio.sampleRate}</b> هرتز · ${f.audio.channels} قناة`);
  } else {
    push('M3', 'الصوت', 'fail', 'مفيش مسار صوت في الفيديو');
  }

  if (res.audio) {
    const A = res.audio;
    // Hard clipping is a flat top: three or more samples in a row pinned at the ceiling.
    // One sample over full scale is what a lossy encoder overshoots to, and it is not
    // the same defect, so it is reported separately instead of failing the film.
    let m4 = 'pass';
    let m4det = `أعلى مستوى <b>${A.peakDb.toFixed(1)} dBFS</b> · متوسط ${A.meanRmsDb.toFixed(1)} dBFS`;
    if (A.flatRuns > 0) {
      m4 = 'fail';
      m4det = `الصوت بيقص: <b>${A.flatRuns}</b> مكان فيه ٣ عيّنات متتالية أو أكتر عند الحد الأقصى (أطولها ${A.longestFlat} عيّنة)`;
    } else if (A.above1 > 0) {
      m4 = 'review';
      m4det = `أعلى قمة <b>+${A.peakDb.toFixed(2)} dB</b> · ${A.above1} عيّنة فوق الحد الأقصى بس مفيش قمة مسطحة — ده ترميز، مش قص في الأصل`;
    }
    push('M4', 'كليبينج في الصوت', m4, m4det);

    const sil = res.audio.silent;
    push('M5', 'فترات صمت', sil.length ? 'fail' : 'pass',
      sil.length ? `<span dir="ltr">${sil.map((s) => `<b>${fmtTime(s.start)}</b>–${fmtTime(s.end)}`).join(' · ')}</span>` : 'مفيش صمت أطول من ثانية');
  }

  push('M6', 'فريمات متجمدة', res.frozen.length ? 'fail' : 'pass',
    res.frozen.length
      ? `<span dir="ltr">${res.frozen.map((x) => `<b>${fmtTime(x.start)}</b>–${fmtTime(x.end)}`).join(' · ')}</span>`
      : `مفيش تجميد جوه مشهد متحرك${res.staticHolds.length ? ` · ${res.staticHolds.length} مشهد ثابت/زوم بطيء (طبيعي في الحلقات)` : ''}`);

  push('M7', 'صور مكررة (ومفيش تكرار)', res.repeats.length ? 'fail' : 'pass',
    res.repeats.length
      ? `${res.repeats.length} صورة اتكررت — ${res.repeats.map((r) => r.count).join(' + ')} ظهور`
      : 'مفيش صورة اتكررت في أكتر من موضع');

  const bars = res.bars && !res.bars.none ? res.bars : null;
  push('M8', 'حواف سودا (Letterbox)', bars ? 'fail' : 'pass',
    bars ? `شريط فوق <b>${bars.top}px</b> وتحت <b>${bars.bottom}px</b> (${Math.round(bars.coverage * 100)}% من الفريمات)` : 'مفيش حواف سودا ثابتة');

  push('M9', 'فريمات سودا', res.black.length ? 'fail' : 'pass',
    res.black.length ? `<span dir="ltr">${res.black.map((x) => `<b>${fmtTime(x.start)}</b>–${fmtTime(x.end)}`).join(' · ')}</span>`
      : 'مفيش قطع أسود (الكروت الغامقة مش بتتحسب سودا)');

  push('M10', 'تغيّر إضاءة أو لون بين المقاطع', res.steps.length ? 'fail' : 'pass',
    res.steps.length
      ? `<span dir="ltr">${res.steps.slice(0, 8).map((s) => `<b>${fmtTime(s.t)}</b> (Δ${s.dLuma > 0 ? '+' : ''}${s.dLuma.toFixed(0)})`).join(' · ')}</span>` + (res.steps.length > 8 ? ` و${res.steps.length - 8} كمان` : '')
      : 'الإضاءة واللون ثابتين بين المقاطع');

  if (res.tail.logo.supplied) {
    const L = res.tail.logo;
    push('M11', 'اللوجو في آخر ١١ ثانية', L.present ? 'pass' : 'fail',
      L.present ? `موجود من <b>${fmtTime(L.first)}</b> لـ <b>${fmtTime(L.last)}</b> (تطابق ${(L.bestScore * 100).toFixed(0)}%)`
        : `مالقيتوش — أقوى تطابق ${(L.bestScore * 100).toFixed(0)}%`);
  } else {
    push('M11', 'اللوجو في آخر ١١ ثانية', 'review', 'مفيش صورة لوجو مرفوعة — ارفع اللوجو وأعد الفحص');
  }

  const P = res.tail.progressBar;
  let pSt = 'review', pDet = 'مش قادر أقيسه على الفيديو ده';
  if (P) {
    if (P.present) { pSt = 'pass'; pDet = `عرض الشريط من <b>${Math.round(P.first * 100)}%</b> لـ <b>${Math.round(P.last * 100)}%</b>`; }
    else if (P.last < 0.02) { pSt = 'review'; pDet = 'مالقيتش شريط واضح في آخر ١١ ثانية — تأكيد يدوي'; }
    else { pSt = 'fail'; pDet = `الشريط مش بيكبر (${Math.round(P.first * 100)}% → ${Math.round(P.last * 100)}%)`; }
  }
  push('M12', 'شريط التقدم في آخر ١١ ثانية', pSt, pDet);

  return rules;
}

/* ---------------------------------------------------------------- rendering */
function render(res) {
  const f = res.facts;
  const rules = buildRules(res);
  const fails = rules.filter((r) => r.status === 'fail');
  const reviews = rules.filter((r) => r.status === 'review');
  state.result = { res, rules };

  const v = $('verdict');
  v.className = 'verdict ' + (fails.length ? 'fail' : 'pass');
  v.innerHTML = `<span class="badge">${fails.length ? '⚠️ فشل ميكانيكي' : '✅ الفحص الميكانيكي سليم'}</span>
    <span class="txt">${fails.length ? `${fails.length} قاعدة ميكانيكية فاشلة` : 'مفيش قاعدة ميكانيكية فاشلة'}
    ${reviews.length ? ` · ${reviews.length} محتاجة تأكيد` : ''} · حكم القواعد اليدوية بيتحدد بعد المراجعة</span>`;

  $('facts').innerHTML = [
    ['الدقة', `<span dir="ltr">${f.width}×${f.height}</span>`],
    ['الفريمات', `${f.fps.toFixed(2)} fps`],
    ['المدة', fmtTime(f.duration)],
    ['الحجم', fmtBytes(f.size)],
    ['الفيديو', (f.codec || '—').split('.')[0] || '—'],
    ['الصوت', f.audio ? `${f.audio.sampleRate} Hz · ${f.audio.channels}ch` : 'مفيش'],
    ['البتريت', f.vBitrate ? `${(f.vBitrate / 1e6).toFixed(2)} Mbps` : '—'],
    ...(f.parts > 1 ? [['الأجزاء', `${f.parts}`]] : []),
    ['وقت الفحص', `${f.totalSeconds} ث`],
  ].map(([k, val]) => `<div class="fact"><div class="k">${k}</div><div class="v">${val}</div></div>`).join('');

  $('rules').innerHTML = rules.map((r) => `
    <div class="rule ${r.status}">
      <span class="st">${r.status === 'pass' ? 'PASS' : r.status === 'fail' ? 'FAIL' : 'تأكيد'}</span>
      <div class="body"><div class="name">${r.id} · ${r.name}</div><div class="det">${r.detail}</div></div>
    </div>`).join('');

  state.activeTab = 'repeats';
  renderTab();
  window.__qcjson = buildJson();
  $('results').classList.remove('hidden');
  $('results').scrollIntoView({ behavior: 'smooth', block: 'start' });
}

function renderTab() {
  const { res } = state.result;
  const body = $('tabbody');
  const tab = state.activeTab;
  document.querySelectorAll('#tabs button').forEach((b) => b.setAttribute('aria-pressed', String(b.dataset.tab === tab)));

  if (tab === 'repeats') {
    if (!res.repeats.length) { body.innerHTML = '<div class="hint">مفيش صور مكررة.</div>'; return; }
    body.innerHTML = res.repeats.map((r, i) => `
      <div style="margin-top:12px">
        <div style="display:flex;gap:10px;align-items:center">
          ${r.thumb ? `<img src="${r.thumb}" style="width:96px;height:54px;object-fit:cover;border-radius:8px;flex:none">` : ''}
          <div><b>صورة ${i + 1}</b> — ${r.count} ظهور</div>
        </div>
        <table><tr><th>#</th><th>من</th><th>لـ</th><th>المدة</th></tr>
        ${r.windows.map((w, k) => `<tr><td class="num">${k + 1}</td><td class="num">${fmtTime(w.start)}</td><td class="num">${fmtTime(w.end)}</td><td class="num">${(w.end - w.start).toFixed(2)} ث</td></tr>`).join('')}
        </table>
      </div>`).join('');
  } else if (tab === 'frozen') {
    body.innerHTML = res.frozen.length
      ? `<table><tr><th>من</th><th>لـ</th><th>المدة</th></tr>${res.frozen.map((x) => `<tr><td class="num">${fmtTime(x.start)}</td><td class="num">${fmtTime(x.end)}</td><td class="num">${(x.end - x.start + 1 / state.fps).toFixed(2)} ث</td></tr>`).join('')}</table>`
      : '<div class="hint">مفيش فريمات متجمدة.</div>';
    if (res.staticHolds && res.staticHolds.length) {
      body.innerHTML += `<h3 style="margin-top:14px;font-size:13px">مشاهد ثابتة (مش عيب)</h3><table><tr><th>من</th><th>لـ</th><th>المدة</th></tr>${res.staticHolds.slice(0, 40).map((x) => `<tr><td class="num">${fmtTime(x.start)}</td><td class="num">${fmtTime(x.end)}</td><td class="num">${(x.end - x.start + 1 / state.fps).toFixed(1)} ث</td></tr>`).join('')}</table>`;
    }
    if (res.black.length) {
      body.innerHTML += `<h3 style="margin-top:14px;font-size:13px">فريمات سودا</h3><table><tr><th>من</th><th>لـ</th></tr>${res.black.map((x) => `<tr><td class="num">${fmtTime(x.start)}</td><td class="num">${fmtTime(x.end)}</td></tr>`).join('')}</table>`;
    }
  } else if (tab === 'steps') {
    body.innerHTML = res.steps.length
      ? `<table><tr><th>الثانية</th><th>Δ إضاءة</th><th>Δ لون</th></tr>${res.steps.map((s) => `<tr><td class="num">${fmtTime(s.t)}</td><td class="num">${s.dLuma > 0 ? '+' : ''}${s.dLuma.toFixed(1)}</td><td class="num">${s.dColor.toFixed(1)}</td></tr>`).join('')}</table>`
      : '<div class="hint">مفيش تغيّر مفاجئ في الإضاءة أو اللون.</div>';
  } else if (tab === 'audio') {
    if (!res.audio) { body.innerHTML = '<div class="hint">مفيش صوت.</div>'; return; }
    const a = res.audio;
    body.innerHTML = `
      <table><tr><th>الدقيقة</th><th>RMS</th><th>القمة</th></tr>
      ${a.perMin.map((m) => `<tr><td class="num">${m.minute + 1}</td><td class="num">${isFinite(m.rmsDb) ? m.rmsDb.toFixed(1) + ' dB' : '—'}</td><td class="num">${(m.peak * 100).toFixed(0)}%</td></tr>`).join('')}</table>
      ${a.silent.length ? `<h3 style="margin-top:14px;font-size:13px">فترات صمت</h3><table><tr><th>من</th><th>لـ</th></tr>${a.silent.map((s) => `<tr><td class="num">${fmtTime(s.start)}</td><td class="num">${fmtTime(s.end)}</td></tr>`).join('')}</table>` : ''}`;
  }
}

function buildJson() {
  const { res, rules } = state.result;
  const f = res.facts;
  const fails = rules.filter((r) => r.status === 'fail');
  const now = new Date();
  const pad = (n) => String(n).padStart(2, '0');
  const date = `${now.getFullYear()}-${pad(now.getMonth() + 1)}-${pad(now.getDate())}`;
  return {
    id: `${($('episode').value || 'ep').toLowerCase()}-${date}`,
    date,
    channel: 'untold-secrets',
    episode: $('episode').value || '',
    title: '',
    runtime_seconds: +f.duration.toFixed(2),
    rules_version: $('rulesver').value || 'v4.0',
    verdict: 'pending',
    verdict_text: fails.length
      ? `فحص ميكانيكي: ${fails.length} قاعدة فاشلة — بانتظار حكم القواعد اليدوية`
      : 'فحص ميكانيكي سليم — بانتظار حكم القواعد اليدوية',
    mechanical_verdict: fails.length ? 'fail' : 'pass',
    failed_rules: fails.map((r) => ({
      rule: r.id,
      name: r.name,
      at: r.at != null ? r.at : (res.steps[0] ? res.steps[0].t : 0),
      note: r.detail.replace(/<[^>]+>/g, ''),
    })),
    attempt: 1,
    source: { file: (state.files || []).map((x) => x.name).join(' + '), size: f.size, parts: f.parts || 1 },
    mechanical: {
      facts: f,
      frozen: res.frozen.map((x) => ({ start: x.start, end: x.end })),
      staticHolds: res.staticHolds.map((x) => ({ start: x.start, end: x.end })),
      black: res.black,
      bars: res.bars,
      steps: res.steps,
      repeats: res.repeats.map((r) => ({ count: r.count, windows: r.windows })),
      stillCount: res.stills,
      dupdbg: res.dupdbg,
      tail: res.tail,
      audio: res.audio ? {
        sampleRate: res.audio.sampleRate, channels: res.audio.channels,
        peak: res.audio.peak, peakDb: res.audio.peakDb, flatRuns: res.audio.flatRuns,
        above1: res.audio.above1, longestFlat: res.audio.longestFlat,
        silent: res.audio.silent, perMin: res.audio.perMin,
      } : null,
    },
  };
}

/* ---------------------------------------------------------------- download presets */
function userCanPick() {
  // a save picker needs a real tap; without one the browser shows nothing
  if (!window.showSaveFilePicker) return false;
  try { return navigator.userActivation ? navigator.userActivation.isActive : true; } catch (e) { return true; }
}

async function saveFileToDisk(blobOrFile, name) {
  if (userCanPick()) {
    try {
      const handle = await window.showSaveFilePicker({ suggestedName: name });
      const w = await handle.createWritable();
      await w.write(blobOrFile);
      await w.close();
      return true;
    } catch (e) {
      if (e.name === 'AbortError') throw e;
      /* fall through to the plain download */
    }
  }
  const url = URL.createObjectURL(blobOrFile);
  const a = document.createElement('a');
  a.href = url; a.download = name; a.click();
  setTimeout(() => URL.revokeObjectURL(url), 60000);
  return true;
}

async function convertPreset(kind) {
  const file = state.file;
  if (!file) return;
  if (state.files && state.files.length > 1) { $('dlhint').textContent = 'التحميل بيشتغل على الجزء الأول بس — افتح الملف الكامل لو عايز نسخة.'; }
  const hint = $('dlhint');
  const bar = $('dlbar'), fill = $('dlbarfill');
  const from = parseFloat($('from').value) || 0;
  const to = parseFloat($('to').value) || state.duration;
  const base = (file.name || 'video').replace(/\.[^.]+$/, '');
  hint.textContent = 'جاري التجهيز...';
  bar.classList.remove('hidden'); fill.style.width = '0%';

  try {
    if (kind === 'original') {
      await saveFileToDisk(file, file.name || 'video.mp4');
      hint.textContent = 'تم حفظ الأصل.';
      return;
    }
    const input = new Input({ formats: ALL_FORMATS, source: new BlobSource(file) });
    const name = kind === 'audio' ? `${base}-audio.m4a`
      : kind === 'wa' ? `${base}-whatsapp.mp4`
        : kind === 'slice' ? `${base}-${Math.round(from)}-${Math.round(to)}.mp4`
          : `${base}-720p.mp4`;

    const opts = { input, tracks: 'primary' };
    if (kind === 'p720') opts.video = { width: 1280, height: 720, fit: 'contain' };
    if (kind === 'wa') {
      const dur = Math.max(1, to - from);
      const targetBits = 58 * 8 * 1024 * 1024; // 58 MB ceiling
      const vBitrate = Math.max(220000, Math.min(1500000, Math.round(targetBits / dur - 64000)));
      opts.video = { width: 854, height: 480, fit: 'contain', bitrate: vBitrate };
      opts.audio = { bitrate: 64000 };
    }
    if (kind === 'audio') opts.video = { discard: true };
    if (kind === 'slice') opts.trim = { start: from, end: to };
    if (kind === 'wa') opts.trim = { start: from, end: to };

    let writable = null;
    if (userCanPick()) {
      try {
        const handle = await window.showSaveFilePicker({ suggestedName: name });
        writable = await handle.createWritable();
      } catch (e) { if (e.name === 'AbortError') { hint.textContent = 'اتلغى.'; bar.classList.add('hidden'); return; } }
    }
    let target;
    if (writable) {
      target = new StreamTarget(new WritableStream({
        write(chunk) { return writable.write(chunk.data); },
        close() { return writable.close(); },
        abort(e) { return writable.abort(e); },
      }), { chunked: true, chunkSize: 8 * 1024 * 1024 });
    } else {
      target = new BufferTarget();
    }
    const output = new Output({ format: new Mp4OutputFormat(), target });
    const conversion = await Conversion.init({ ...opts, output });
    if (!conversion.isValid) { hint.textContent = 'التحويل ده مش مدعوم على الفيديو دا.'; bar.classList.add('hidden'); return; }
    conversion.onProgress = (p) => { fill.style.width = pct(p * 100) + '%'; hint.textContent = `جاري التحويل ${Math.round(p * 100)}%`; };
    await conversion.execute();
    if (!writable) {
      const blob = new Blob([target.buffer], { type: kind === 'audio' ? 'audio/mp4' : 'video/mp4' });
      await saveFileToDisk(blob, name);
    }
    hint.textContent = 'خلص التحويل.';
    fill.style.width = '100%';
  } catch (e) {
    hint.textContent = 'التحويل ماقدرش يكمل: ' + (e && e.message ? e.message : 'خطأ غير معروف');
  } finally {
    setTimeout(() => bar.classList.add('hidden'), 4000);
  }
}

/* ---------------------------------------------------------------- wire up */
function setProgress(p) {
  const pctv = p.total ? pct((p.done / p.total) * 100) : 0;
  $('bar').style.width = pctv + '%';
  const phase = { video: 'فحص الفريمات', audio: 'فحص الصوت', post: 'تجميع النتيجة' }[p.phase] || 'جاري الفحص';
  $('phase').textContent = phase;
  const partLabel = p.parts > 1 ? ` · جزء ${p.part}/${p.parts}` : '';
  $('phase').textContent = phase + partLabel;
  $('ptext').textContent = p.phase === 'video'
    ? `فريم ${p.done} من ~${p.total} · الثانية ${fmtTime(p.t || 0)}`
    : phase + '...';
}

async function start() {
  if (!(state.files && state.files.length) || state.running) return;
  clearFail();
  state.running = true; state.cancelled = false;
  $('start').disabled = true;
  $('results').classList.add('hidden');
  $('prog').style.display = 'block';
  $('cancel').classList.remove('hidden');
  const t0 = performance.now();
  const timer = setInterval(() => { $('ptime').textContent = ((performance.now() - t0) / 1000).toFixed(0) + ' ث'; }, 500);
  let lock = null;
  try { if (navigator.wakeLock) lock = await navigator.wakeLock.request('screen'); } catch (e) { /* not fatal */ }

  try {
    const res = await analyze(state.files, state.logo, setProgress);
    await attachThumbs(res);
    render(res);
  } catch (e) {
    const code = e && e.code;
    if (code === 'CANCEL') fail('اتلغى الفحص.');
    else if (code === 'FORMAT') fail('مش عارف أقرا الملف ده.', 'لو الملف من كاميرا أو محرر غريب، حوّله MP4 (H.264) وجرب تاني.');
    else if (code === 'CODEC') fail('المتصفح مش قادر يفك ترميز الفيديو ده.', 'الملفات H.264 / MP4 شغالة على طول. جرّب نسخة 720p أو حوّل الملف.');
    else if (code === 'NOVIDEO') fail('الملف فيه صوت بس من غير صورة.');
    else if (e instanceof RangeError || /memory|allocation/i.test(String(e && e.message))) {
      fail('الجهاز خلص ذاكرة وهو بيفحص الفيديو.', 'جرّب مقطع أقصر: حدد «من ثانية» و«لثانية» وجرب تاني، أو افتح الصفحة على لابتوب.');
    } else fail('الفحص وقف: ' + (e && e.message ? e.message : 'خطأ غير معروف'), 'لو الملف كبير جداً، جرّب مقطع أقصر.');
  } finally {
    clearInterval(timer);
    state.running = false;
    $('start').disabled = false;
    $('prog').style.display = 'none';
    if (lock) { try { lock.release(); } catch (e) {} }
  }
}

async function attachThumbs(res) {
  if (!res.repeats.length || !state.parts || !state.parts.length) return;
  const canvas = new OffscreenCanvas(120, 68);
  const ctx = canvas.getContext('2d');
  for (let i = 0; i < res.repeats.length; i++) {
    const w = res.repeats[i].windows[0];
    const t = w.start + (w.end - w.start) / 2;
    const part = state.parts.find((p) => t >= p.offset && t < p.offset + p.duration) || state.parts[0];
    const sink = new VideoSampleSink(part.track);
    for await (const s of sink.samplesAtTimestamps([Math.max(0, t - part.offset)])) {
      if (s) {
        try {
          s.draw(ctx, 0, 0, 120, 68);
          const blob = await canvas.convertToBlob({ type: 'image/jpeg', quality: 0.6 });
          res.repeats[i].thumb = URL.createObjectURL(blob);
        } catch (e) { /* thumbnails are cosmetic */ } finally { s.close(); }
      }
    }
  }
}

function pickFile(files) {
  const list = Array.from(files || []).filter(Boolean);
  if (!list.length) return;
  // parts are stitched in name order, so part02 lands after part01
  list.sort((a, b) => a.name.localeCompare(b.name, undefined, { numeric: true }));
  state.files = list;
  state.file = list[0];
  const total = list.reduce((a, f) => a + f.size, 0);
  const p = $('picked');
  p.style.display = 'block';
  p.innerHTML = list.length === 1
    ? `📄 <b>${list[0].name}</b><br>${fmtBytes(list[0].size)} · ${list[0].type || 'فيديو'}`
    : `📄 <b>${list.length} أجزاء</b> · ${fmtBytes(total)}<br>${list.map((f, i) => `${i + 1}. ${f.name} (${fmtBytes(f.size)})`).join('<br>')}`;
  $('start').disabled = false;
  $('results').classList.add('hidden');
  clearFail();
}

$('drop').addEventListener('click', () => $('file').click());
$('file').addEventListener('change', (e) => pickFile(e.target.files));
['dragover', 'dragenter'].forEach((ev) => $('drop').addEventListener(ev, (e) => { e.preventDefault(); $('drop').classList.add('over'); }));
['dragleave', 'drop'].forEach((ev) => $('drop').addEventListener(ev, () => $('drop').classList.remove('over')));
$('drop').addEventListener('drop', (e) => { e.preventDefault(); pickFile(e.dataTransfer.files); });
$('logo').addEventListener('change', async (e) => {
  const f = e.target.files[0];
  state.logo = f ? await createImageBitmap(f) : null;
});
$('start').addEventListener('click', start);
$('cancel').addEventListener('click', () => { state.cancelled = true; });
$('tabs').addEventListener('click', (e) => {
  const b = e.target.closest('button[data-tab]');
  if (!b) return;
  state.activeTab = b.dataset.tab;
  renderTab();
});
$('savejson').addEventListener('click', async () => {
  if (!state.result) return;
  const json = JSON.stringify(buildJson(), null, 1);
  const blob = new Blob([json], { type: 'application/json' });
  const name = (buildJson().id || 'review') + '.json';
  try { await saveFileToDisk(blob, name); } catch (e) { /* user cancelled */ }
});
$('share').addEventListener('click', async () => {
  if (!state.result) return;
  const json = JSON.stringify(buildJson(), null, 1);
  const file = new File([json], (buildJson().id || 'review') + '.json', { type: 'application/json' });
  if (navigator.canShare && navigator.canShare({ files: [file] })) {
    try { await navigator.share({ files: [file], title: 'نتيجة فحص الفيديو' }); return; } catch (e) { return; }
  }
  $('savejson').click();
});
document.querySelectorAll('[data-dl]').forEach((b) => b.addEventListener('click', () => convertPreset(b.dataset.dl)));

/* honest capability gate */
if (typeof VideoDecoder === 'undefined') {
  fail('المتصفح ده مش بيدعم فحص الفيديو.', 'افتح الصفحة في Chrome على الأندرويد أو على الكمبيوتر.');
  $('start').disabled = true;
}
