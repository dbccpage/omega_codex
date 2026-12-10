"""Read-only, post-collection ledger audit; no provider calls or billing claims."""
import argparse
from decimal import Decimal, ROUND_CEILING
import hashlib
import json
from pathlib import Path
import sqlite3


def audit(root, export=None):
    root=Path(root)
    if (root/'manifest.json').exists():
        manifest=json.loads((root/'manifest.json').read_bytes())
        assert manifest['protocol']=='procurement-format-v6' and manifest['arms']==['A','B','C'] and manifest['n']==60 and manifest['samples']==3
        shards, expected_calls = 9, 540
        assert manifest['budget']['max_shards']==shards
    else:
        shards, expected_calls = 6, 360  # Small legacy custody unit fixture.
    portable=root/'accounting-states.jsonl'
    if portable.exists():
        states=[json.loads(s) for s in portable.read_text(encoding='utf8').splitlines()]
    else:
        states=[]
        for shard in range(shards):
            p=(root/f'accounting-{shard}.sqlite3').resolve()
            with sqlite3.connect('file:'+p.as_posix()+'?mode=ro',uri=True) as db:
                rows=db.execute('select state from provider_budget').fetchall()
                assert len(rows)==1
                states.append(dict(shard=shard,state=json.loads(rows[0][0])))
    if (root/'replies.jsonl').exists():
        replies=[json.loads(s) for s in (root/'replies.jsonl').read_text(encoding='utf8').splitlines()]
    else:
        replies=[json.loads(p.read_bytes()) for p in (root/'replies').glob('*.json')]
    records={f"{r['id']}-{r['arm']}-{r['sample']}":r for r in replies}
    assert len(states)==shards and len(records)==len(replies)==expected_calls
    seen=set();spent=0;reported=Decimal(0)
    for row in states:
        s=row['state'];claims=s['action_claims'];attempts=s['attempts']
        assert len(claims)==len(attempts)==s['run_scope']['max_calls']==60
        assert set(claims)==set(attempts)
        assert sum(c['charged'] for c in claims.values())==s['spent']<=s['limit']==50000
        assert s['run_scope']['limit_microusd']==50000
        for action,c in claims.items():
            assert action not in seen
            seen.add(action);r=records[action]
            assert r['shard']==row['shard'] and c['state']==attempts[action]['state']=='settled'
            assert c['model']==r['served_model'] and c['wire_sha256']==r['wire_sha256']
            assert c['wire_file']==hashlib.sha256(action.encode()).hexdigest()+'.wire'
            cost=Decimal(str(r['cost_usd']))
            assert Decimal(str(c['reported_cost_usd']))==cost
            assert c['charged']==c['actual']==int((cost*1000000).to_integral_value(rounding=ROUND_CEILING))
            reported+=cost
        spent+=s['spent']
    assert seen==set(records)
    if export:
        Path(export).write_text(''.join(json.dumps(s,sort_keys=True,separators=(',',':'))+'\n' for s in states),encoding='utf8')
    return dict(calls=len(seen),settled_attempts=len(seen),reported_usd=str(reported),ledger_charged_microusd=spent,total_allowance_microusd=shards*50000,
                scope='Host ledger and provider-reported usage; not an independent provider billing audit or hard provider spend cap.')


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('root',type=Path);p.add_argument('--export',type=Path);a=p.parse_args()
    print(json.dumps(audit(a.root,a.export),indent=2))
