# لوحة إحصائيات القنوات
لوحة متابعة يومية لقنواتنا (يوتيوب أصدقاء الغابة أولًا، وباقي القنوات وتيك توك لاحقًا).
- التحديث: GitHub Action يوميًا 06:00 بتوقيت القاهرة، يقرأ الأرقام الرسمية من YouTube Data API v3.
- البيانات في `data/data.json` و`data/history.json`، والعرض من `index.html` على GitHub Pages.
- لإضافة قناة: ضيف الـhandle بتاعها في `CHANNEL_HANDLES` داخل `fetch_stats.py`.
