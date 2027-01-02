"""Replay original or formula-removal receipts with the frozen scorer."""
import json
import sys
from pathlib import Path
from .screen import inscription, checks
from .next_prompts import PROMPTS

r = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
source = Path(sys.argv[1]).parent.name
if source == "screen":
    expected = inscription(r["level"], r["spin"])
elif source == "next_screen" and r["spin"] == 2:
    expected = PROMPTS[r["level"]]
else:
    raise SystemExit("unrecognized receipt screen")
if r["request"]["messages"] != [{"role": "user", "content": expected}]:
    raise SystemExit("request mismatch")
result = checks(r["raw_response"], r["spin"])
print(json.dumps(result))
sys.exit(result["status"] != "pass" or r["finish"] != "stop")
