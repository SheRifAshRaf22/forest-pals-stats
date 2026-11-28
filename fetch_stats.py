#!/usr/bin/env python3
"""Daily stats collector for the channels dashboard.
Reads YouTube Data API v3 (public data only) and writes data/data.json + data/history.json.
"""
import json, os, sys, urllib.request, urllib.parse, datetime

API_KEY = os.environ["YT_API_KEY"]
# Both team channels (public data only).
CHANNEL_HANDLES = ["@forestpalsofficial", "@UntoldSecretsEgypt"]

def api(endpoint, params):
    params = dict(params, key=API_KEY)
    url = "https://www.googleapis.com/youtube/v3/" + endpoint + "?" + urllib.parse.urlencode(params)
    with urllib.request.urlopen(url, timeout=30) as r:
        return json.load(r)

def collect_channel(handle):
    ch = api("channels", {"part": "snippet,statistics,contentDetails", "forHandle": handle})["items"][0]
    uploads = ch["contentDetails"]["relatedPlaylists"].get("uploads", "")
    items, token = [], None
    while uploads:
        p = {"part": "contentDetails", "playlistId": uploads, "maxResults": 50}
        if token: p["pageToken"] = token
        try:
            pl = api("playlistItems", p)
        except urllib.error.HTTPError as e:
            if e.code == 404: break  # brand-new channel: empty uploads playlist
            raise
        items += [i["contentDetails"]["videoId"] for i in pl["items"]]
        token = pl.get("nextPageToken")
        if not token: break
    videos = []
    for i in range(0, len(items), 50):
        v = api("videos", {"part": "snippet,statistics", "id": ",".join(items[i:i+50])})
        for it in v["items"]:
            s, st = it["snippet"], it["statistics"]
            videos.append({
                "id": it["id"],
                "title": s["title"],
                "published": s["publishedAt"][:10],
                "views": int(st.get("viewCount", 0)),
                "likes": int(st.get("likeCount", 0)),
                "comments": int(st.get("commentCount", 0)),
                "url": "https://www.youtube.com/watch?v=" + it["id"],
                "thumbnail": s["thumbnails"].get("medium", {}).get("url", ""),
            })
    videos.sort(key=lambda v: v["published"], reverse=True)
    st = ch["statistics"]
    return {
        "id": ch["id"],
        "title": ch["snippet"]["title"],
        "handle": handle,
        "avatar": ch["snippet"]["thumbnails"].get("medium", {}).get("url", ""),
        "subs": int(st.get("subscriberCount", 0)),
        "views": int(st.get("viewCount", 0)),
        "video_count": int(st.get("videoCount", 0)),
        "videos": videos,
    }

def main():
    os.makedirs("data", exist_ok=True)
    channels = [collect_channel(h) for h in CHANNEL_HANDLES]
    now = datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")
    with open("data/data.json", "w", encoding="utf-8") as f:
        json.dump({"updated_at": now, "channels": channels}, f, ensure_ascii=False, indent=1)
    today = now[:10]
    hist = []
    if os.path.exists("data/history.json"):
        with open("data/history.json", encoding="utf-8") as f:
            hist = json.load(f)
    hist = [h for h in hist if not (h["date"] == today and h["channel"] in {c["id"] for c in channels})]
    for c in channels:
        hist.append({"date": today, "channel": c["id"], "subs": c["subs"], "views": c["views"], "videos": c["video_count"]})
    hist.sort(key=lambda h: h["date"])
    with open("data/history.json", "w", encoding="utf-8") as f:
        json.dump(hist, f, ensure_ascii=False, indent=1)
    print("ok:", [(c["handle"], c["subs"], c["views"], c["video_count"]) for c in channels])

if __name__ == "__main__":
    main()
