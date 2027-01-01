"""Replay a recorded screen receipt against the frozen scorer."""
import json
import sys
from screen import inscription, checks

r = json.load(open(sys.argv[1], encoding='utf-8'))
message = r['request']['messages']
if message != [{'role': 'user', 'content': inscription(r['level'], r['spin'])}]:
    raise SystemExit('request mismatch')
result = checks(r['raw_response'], r['spin'])
print(json.dumps(result))
sys.exit(result['status'] != 'pass' or r['finish'] != 'stop')
