"""Read-only accounting/request replay for a complete capsule or stopped raw run.

No credentials, provider calls, output repair or quality-oracle imports.
"""
import argparse
import base64
from decimal import Decimal, ROUND_CEILING
import json
from pathlib import Path
import sqlite3
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from prepare import canonical, sha
from evidence import controlled_read


def audit(root):
    root=Path(root)
    read=lambda n:controlled_read(root,n)
    m=json.loads(read('manifest.json'))
    manifest_sha=sha(read('manifest.json'))
    if manifest_sha!=read('manifest.sha256').decode().strip():raise ValueError('manifest drift')
    prompts={p['id']:p for p in map(json.loads,read('prompts.jsonl').splitlines())}
    portable=(root/'replies.jsonl').exists()
    replies=[json.loads(s) for s in read('replies.jsonl').splitlines()] if portable else [json.loads(read('replies/'+p.name)) for p in sorted((root/'replies').glob('*.json'))]
    if portable:
        wires={w['action']:base64.b64decode(w['bytes_base64'],validate=True) for w in map(json.loads,read('wires.jsonl').splitlines())}
        states=[json.loads(s) for s in read('accounting-states.jsonl').splitlines()]
    else:
        wires={};states=[]
        for p in sorted(root.glob('accounting-*.sqlite3')):
            read(p.name)
            with sqlite3.connect('file:'+p.resolve().as_posix()+'?mode=ro',uri=True) as db:
                rows=db.execute('select state from provider_budget').fetchall()
                if len(rows)!=1:raise ValueError('ledger row count')
                states.append(dict(shard=int(p.stem.split('-')[-1]),state=json.loads(rows[0][0])))
    records={f"{r['id']}-{r['arm']}-{r['sample']}":r for r in replies}
    if len(records)!=len(replies):raise ValueError('duplicate receipt')
    seen=set();reported=Decimal(0);charged=allowance=reasoning=missing_reasoning=max_output=0
    for row in states:
        s=row['state'];claims=s['action_claims'];attempts=s['attempts'];scope=s['run_scope']
        if set(claims)!=set(attempts) or not len(claims)<=scope['max_calls']<=64:
            raise ValueError('attempt/call multiplicity')
        if not s['spent']==sum(c['charged'] for c in claims.values())<=s['limit']==scope['limit_microusd']==m['budget']['shard_estimated_microusd']:
            raise ValueError('ledger totals/limit')
        charged+=s['spent'];allowance+=s['limit']
        for action,c in claims.items():
            if action in seen:raise ValueError('duplicate action')
            seen.add(action);r=records[action];p=prompts[r['id']][r['arm']]
            binding=dict(system=p['system'],user=p['user'],model=m['model'],temperature=m['temperature'],max_tokens=m['max_tokens'])
            wire=wires[action] if portable else read(f"accounting-{r['shard']}.sqlite3.replies/{sha(action.encode())}.wire")
            w=json.loads(wire);usage=w['usage'];choice=w['choices'][0];cost=Decimal(str(usage['cost']))
            if r['request_sha256']!=sha(canonical(binding)) or r['wire_sha256']!=sha(wire) or r['reply_sha256']!=sha(r['reply'].encode()) or choice['message']['content']!=r['reply']:
                raise ValueError('request/raw reply binding')
            if c['wire_sha256']!=r['wire_sha256'] or c['wire_file']!=sha(action.encode())+'.wire' or r['shard']!=row['shard']:
                raise ValueError('ledger wire binding')
            if r['accounting_state']!='CompletedSettled' or c['state']!=attempts[action]['state'] or c['state']!='settled':
                raise ValueError('unsettled action')
            if not w['model']==r['requested_model']==r['served_model']==c['model']==m['model'] or r['provider']!='openrouter':
                raise ValueError('model/provider mismatch')
            if not cost>=0 or cost!=Decimal(str(r['cost_usd'])) or cost!=Decimal(str(c['reported_cost_usd'])) or c['charged']!=c['actual'] or c['charged']!=int((cost*1000000).to_integral_value(rounding=ROUND_CEILING)):
                raise ValueError('reported cost/rounding mismatch')
            if r['input_tokens']!=usage['prompt_tokens'] or r['output_tokens']!=usage['completion_tokens'] or r['finish_reason']!=choice['finish_reason']:
                raise ValueError('usage metadata mismatch')
            if choice['finish_reason']!='stop':raise ValueError('non-normal completion')
            detail=usage.get('completion_tokens_details') or {}
            if 'reasoning_tokens' not in detail:missing_reasoning+=1
            else:reasoning+=detail['reasoning_tokens']
            reported+=cost;max_output=max(max_output,r['output_tokens'])
    if seen!=set(records):raise ValueError('unaccounted receipt')
    partial=(root/'collection-stop.json').exists()
    if not partial and len(records)!=m['n']*m['samples']*len(m['arms']):raise ValueError('incomplete cohort')
    if not portable:
        intents={p.stem for p in (root/'intents').glob('*.json')}
        if intents!=seen:raise ValueError('unreceipted intent')
    return dict(manifest_sha256=manifest_sha,calls=len(records),scopes=len(states),partial=partial,
                provider_reported_usd=str(reported),ledger_microusd=charged,scope_allowances_microusd=allowance,
                reported_reasoning_tokens=reasoning,unreported_reasoning_details=missing_reasoning,
                max_reported_output_tokens=max_output,all_actions_settled=True,
                scope='Local request/wire/accounting replay, not independent provider billing or authenticity attestation.')


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('root',type=Path);a=p.parse_args()
    print(json.dumps(audit(a.root),indent=2))
