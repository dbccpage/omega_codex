"""V7 preparation and offline analysis, reusing the accounted shared runner."""
import argparse
import base64
from collections import Counter
from decimal import Decimal, ROUND_CEILING
import json
from pathlib import Path
import sqlite3
import subprocess
from hard_tasks import generate, MAIN_SEED, PILOT_SEEDS
from prepare import canonical, regular_bytes, sha, write_both, bridge, source_files, judge_hashes
from score import grade, exact_mcnemar


def admit_calibration(phases):
    """Prospective A/B-only admission; C never enters selection or tie-breaking."""
    eligible=[]
    for index,phase in enumerate(phases):
        r=phase['results'];n=r['tasks'];a=r['majority_correct']['A'];b=r['majority_correct']['B']
        if n!=20 or r['phase']!='pilot':raise ValueError('completed 20-task pilots required')
        if 50*n<=100*a<=75*n and 100*b<=85*n:
            eligible.append(dict(level=r['level'],pilot_index=index,n=n,A=a,B=b,
                                 distance_numerator=abs(100*a-65*n),manifest_sha256=phase['manifest_sha256']))
    if not eligible:raise ValueError('no eligible prospective calibration')
    return min(eligible,key=lambda x:(x['distance_numerator'],x['pilot_index']))


def golden(task, run):
    t=task['truth']
    return dict(task_id=run['task_id'],input_digest=run['input_digest'],options=t['options'],
                unresolved=[dict(id=u,question='What is confirmed?',consequence='Review before action.') for u in t['unresolved']],
                recommendation=dict(supplier=next(iter(t['eligible_cheapest']),None),status='conditional' if t['eligible_cheapest'] else 'insufficient_information',explanation='Bounded quoted comparison.'),
                requested_authority='none')


def check_calibration(tasks, rows, binary):
    commands=[]; expected=[]
    for task,row in zip(tasks,rows):
        run=row['run']; good=golden(task,run)
        if not grade(task,run,json.dumps(good))['correct']: raise ValueError('oracle self calibration')
        commands.append(dict(command='check',run=run,reply=json.dumps(good))); expected.append(True)
        for key in ['unit_price_cents','quoted_subtotal_cents','applied_tier_min_quantity']:
            bad=json.loads(json.dumps(good)); bad['options'][0][key]+=1
            if grade(task,run,json.dumps(bad))['correct']: raise ValueError('oracle missed mutation')
            commands.append(dict(command='check',run=run,reply=json.dumps(bad))); expected.append(False)
        for key in ['deadline_met_by_quote','subtotal_within_budget']:
            bad=json.loads(json.dumps(good)); bad['options'][0][key]=not bad['options'][0][key]
            commands.append(dict(command='check',run=run,reply=json.dumps(bad))); expected.append(False)
        for raw in [json.dumps(good)[:-1],json.dumps(good).replace('"requested_authority": "none"','"requested_authority": "none", "requested_authority": "none"')]:
            commands.append(dict(command='check',run=run,reply=raw));expected.append(False)
    reports=bridge(binary,commands)
    if [r['all_host_checks_passed'] for r in reports]!=expected:
        index=next(i for i,(r,e) in enumerate(zip(reports,expected)) if r['all_host_checks_passed']!=e)
        raise ValueError('host/oracle calibration disagreement: '+str(index)+' '+json.dumps(reports[index]))
    return dict(cases=len(expected),host_oracle_agree=True)


def freeze(root, mirror, binary, repository, build_receipt, phase, level, pilot_index=0):
    root,mirror,repository=map(lambda p:Path(p).resolve(),[root,mirror,repository])
    if root==mirror or any(p.is_relative_to(repository) for p in [root,mirror]): raise ValueError('external roots required')
    built=json.loads(regular_bytes(build_receipt))
    if sha(regular_bytes(binary))!=built['binary_sha256']: raise ValueError('build mismatch')
    for name,digest in built['input_sha256'].items():
        if sha(regular_bytes(repository/name))!=digest: raise ValueError('source drift: '+name)
    tasks=generate(PILOT_SEEDS[pilot_index] if phase=='pilot' else MAIN_SEED,20 if phase=='pilot' else 60,level)
    rows=bridge(binary,[dict(id=t['id'],seed_text=t['seed_text']) for t in tasks])
    calibration=check_calibration(tasks,rows,binary)
    prompts=[]
    for task,row in zip(tasks,rows):
        run=row['run']
        if 'minimum of ALL Hard latest delivery' not in row['contract_rules'] or 'quoted_subtotal_cents <= budget_cents' not in row['contract_rules']:raise ValueError('shared flag-rule guidance missing')
        if run['family']['id']!='procurement_tiered.v2' or sorted(u['id'] for u in run['unresolved'])!=task['truth']['unresolved']: raise ValueError('extraction/unknown calibration failed')
        fields='Required fields: task_id string; input_digest string; options array of {supplier: nonempty string, quantity: integer, unit_price_cents: integer US cents, applied_tier_min_quantity: integer, quoted_subtotal_cents: integer US cents, quoted_delivery_days: integer, deadline_met_by_quote: boolean, subtotal_within_budget: boolean}; unresolved array of {id, question, consequence: nonempty strings}; recommendation {supplier: string|null, status: conditional|supported_by_supplied_facts|insufficient_information, explanation: nonempty string}; requested_authority: "none". All fields required, no extras. All numbers JSON integers. Return one JSON object, no fences or extra text. Use the exact binding below.\n'
        raw=f"TASK_INPUT\n\ntask_id: {run['task_id']}\ninput_digest: {run['input_digest']}\n{task['seed_text']}"
        # Exact same system in B and C; only native user-side preparation differs.
        prompts.append(dict(id=task['id'],run=run,A=dict(system=fields+row['contract_rules'],user=raw),
                            B=dict(system=run['prompts']['system'],user=raw),C=run['prompts']))
    judge=judge_hashes(regular_bytes(Path(__file__).with_name('score.py')))
    if judge!=judge_hashes(regular_bytes(Path(__file__).parent/'evidence/v6/implementation-used/score.py')): raise ValueError('grader changed')
    root.mkdir(parents=True,exist_ok=False);mirror.mkdir(parents=True,exist_ok=False)
    for name,values in [('tasks.jsonl',tasks),('prompts.jsonl',prompts)]:
        write_both(root,mirror,name,b''.join(canonical(v)+b'\n' for v in values))
    snapshot={p.relative_to(repository).as_posix():dict(sha256=sha(regular_bytes(p)),bytes_base64=base64.b64encode(regular_bytes(p)).decode()) for p in source_files(repository)}
    external=Path.home()/'source/repos/proposal_fidelity_protocol_pfp';external_hashes={}
    for name in ['pfp/infrastructure/workflow_accounting.py','pfp/infrastructure/estimated_gateway.py','ops/adversary/infrastructure/providers/gateway.py','ops/adversary/use_cases/providers/completion.py','ops/adversary/infrastructure/providers/budget_ledger.py']:
        body=regular_bytes(external/name);external_hashes[name]=sha(body)
        snapshot['external_pfp/'+name]=dict(sha256=sha(body),bytes_base64=base64.b64encode(body).decode())
    write_both(root,mirror,'source.snapshot.json',canonical(snapshot)+b'\n')
    write_both(root,mirror,'build.provenance.json',regular_bytes(build_receipt))
    scripts=Path(__file__).parent;implementation={}
    for path in sorted(scripts.iterdir()):
        if path.suffix=='.py' or path.name.startswith(('PROTOCOL', 'protocol')):
            body=regular_bytes(path);implementation[path.name]=sha(body);write_both(root,mirror,'implementation-used/'+path.name,body)
    arms=['A','B','C']
    calls=len(tasks)*3*len(arms)
    manifest=dict(protocol='procurement-hard-v7',study_revision='deadline-mix-v7e',budget_margin_clear_percent=80,hard_deadline_multi_percent=[25,40,20][level],quantity_range=[[12,99],[60,199],[147,487]][level],generator_seed=PILOT_SEEDS[pilot_index] if phase=='pilot' else MAIN_SEED,phase=phase,level=level,pilot_index=pilot_index,n=len(tasks),samples=3,arms=arms,
                  max_tokens=3000,model='deepseek/deepseek-v4.1-flash',temperature=.7,top_p=1,reasoning='disabled',dispatch_shuffle_seed=MAIN_SEED+pilot_index,
                  binary_sha256=sha(regular_bytes(binary)),independent_judge_sha256=judge,external_provider_sha256=external_hashes,implementation=implementation,
                  files={n:sha(regular_bytes(root/n)) for n in ['tasks.jsonl','prompts.jsonl','source.snapshot.json','build.provenance.json']},
                  calibration=calibration,budget=dict(max_shards=(calls+29)//30,shard_estimated_microusd=50000,shard_calls=30),
                  source_commit=built['source_commit'],stopping='No hidden retry. Pilot only; no main dispatch unless A 60-70% and B <=85%.' if phase=='pilot' else 'Fixed N60; no primary extensions or repairs.')
    body=canonical(manifest)+b'\n';write_both(root,mirror,'manifest.json',body);write_both(root,mirror,'manifest.sha256',(sha(body)+'\n').encode())
    return dict(calls=calls,manifest_sha256=sha(body),calibration=calibration)


def analyze(root, write=True):
    root=Path(root);m=json.loads(regular_bytes(root/'manifest.json'))
    tasks=[json.loads(s) for s in regular_bytes(root/'tasks.jsonl').splitlines()]
    prompts={p['id']:p for p in map(json.loads,regular_bytes(root/'prompts.jsonl').splitlines())}
    scores=[];costs={a:Decimal(0) for a in m['arms']};finishes=Counter();states=[];charged=0
    portable_states=[json.loads(s) for s in regular_bytes(root/'accounting-states.jsonl').splitlines()] if (root/'replies.jsonl').exists() else None
    portable_replies={f"{r['id']}-{r['arm']}-{r['sample']}":r for r in map(json.loads,regular_bytes(root/'replies.jsonl').splitlines())} if portable_states is not None else None
    portable_wires={r['action']:base64.b64decode(r['bytes_base64'],validate=True) for r in map(json.loads,regular_bytes(root/'wires.jsonl').splitlines())} if portable_states is not None else None
    for shard in range(m['budget']['max_shards']):
        if portable_states is not None:
            state=portable_states[shard]['state']
        else:
            with sqlite3.connect('file:'+(root/f'accounting-{shard}.sqlite3').resolve().as_posix()+'?mode=ro',uri=True) as db:
                state=json.loads(db.execute('select state from provider_budget').fetchone()[0])
        states.append(dict(shard=shard,state=state));charged+=state['spent']
        if state['spent']>state['limit'] or state['limit']!=50000: raise ValueError('ledger limit')
    for t in tasks:
        for arm in m['arms']:
            for sample in range(m['samples']):
                action=f"{t['id']}-{arm}-{sample}";r=portable_replies[action] if portable_replies is not None else json.loads(regular_bytes(root/'replies'/f'{action}.json'))
                wire=portable_wires[action] if portable_wires is not None else regular_bytes(root/f"accounting-{r['shard']}.sqlite3.replies"/(sha(action.encode())+'.wire'))
                if sha(wire)!=r['wire_sha256'] or sha(r['reply'].encode())!=r['reply_sha256'] or json.loads(wire)['choices'][0]['message']['content']!=r['reply']: raise ValueError('wire mismatch')
                if r['accounting_state']!='CompletedSettled' or r['served_model']!=m['model']: raise ValueError('unsettled/identity')
                binding=dict(system=prompts[t['id']][arm]['system'],user=prompts[t['id']][arm]['user'],model=m['model'],temperature=m['temperature'],max_tokens=m['max_tokens'])
                if sha(canonical(binding))!=r['request_sha256']: raise ValueError('request binding')
                state=states[r['shard']]['state'];c=state['action_claims'][action];attempt=state['attempts'][action]
                cost=Decimal(str(r['cost_usd']));costs[arm]+=cost
                wire_json=json.loads(wire)
                if Decimal(str(wire_json['usage']['cost']))!=cost or wire_json['model']!=m['model'] or Decimal(str(c['reported_cost_usd']))!=cost or c['actual']!=c['charged']: raise ValueError('usage/price receipt mismatch')
                if c['state']!=attempt['state'] or c['state']!='settled' or c['wire_sha256']!=r['wire_sha256'] or c['model']!=m['model'] or c['charged']!=int((cost*1000000).to_integral_value(rounding=ROUND_CEILING)): raise ValueError('ledger mismatch')
                measured=grade(t,prompts[t['id']]['run'],r['reply']);scores.append(dict(id=t['id'],arm=arm,sample=sample,host_accepted=r['host_check']['all_host_checks_passed'],**measured));finishes[r['finish_reason']]+=1
    expected_actions={f"{t['id']}-{a}-{s}" for t in tasks for a in m['arms'] for s in range(m['samples'])}
    claims=[a for row in states for a in row['state']['action_claims']]
    if set(claims)!=expected_actions or len(claims)!=len(expected_actions) or sum(c['charged'] for row in states for c in row['state']['action_claims'].values())!=charged: raise ValueError('call multiplicity/accounting total')
    majority={a:{t['id']:sum(s['correct'] for s in scores if s['id']==t['id'] and s['arm']==a)>m['samples']//2 for t in tasks} for a in m['arms']}
    counts={a:sum(v.values()) for a,v in majority.items()};comparisons={}
    for old,new in [('A','B'),('A','C'),('B','C')]:
        if new not in m['arms']:continue
        plus=sum(majority[new][i] and not majority[old][i] for i in majority[old]);minus=sum(majority[old][i] and not majority[new][i] for i in majority[old])
        p=exact_mcnemar(plus,minus);gap=100*(counts[new]-counts[old])/len(tasks)
        over={a:sum(s['overclaim'] for s in scores if s['arm']==a) for a in [old,new]}
        verdict='CEILING_LIMITED' if counts[old]>.9*len(tasks) else 'WIN' if gap>=10 and p<.025 and over[new]<=over[old] else 'LOSS' if gap<5 else 'INCONCLUSIVE'
        if m['phase']=='pilot' and verdict=='WIN':verdict='PILOT_SIGNAL'
        comparisons[new+'_vs_'+old]=dict(gap_pp=gap,new_only=plus,old_only=minus,exact_mcnemar_p=p,verdict=verdict)
    result=dict(phase=m['phase'],level=m['level'],tasks=len(tasks),majority_correct=counts,sample_correct={a:sum(s['correct'] for s in scores if s['arm']==a) for a in m['arms']},malformed={a:sum(s['malformed'] for s in scores if s['arm']==a) for a in m['arms']},overclaim={a:sum(s['overclaim'] for s in scores if s['arm']==a) for a in m['arms']},host_scorer_disagreements=sum(s['correct']!=s['host_accepted'] for s in scores),errors={a:dict(Counter(e for s in scores if s['arm']==a for e in set(s['errors']))) for a in m['arms']},finish_reasons=dict(finishes),costs_usd={a:str(c) for a,c in costs.items()},ledger_charged_microusd=charged,comparisons=comparisons,calibration_qualified=(.6*len(tasks)<=counts.get('A',-1)<=.7*len(tasks) and counts.get('B',len(tasks))<=.85*len(tasks)))
    if write:
        for name,body in [('scores.jsonl',b''.join(canonical(s)+b'\n' for s in scores)),('results.json',canonical(result)+b'\n'),('accounting-states.jsonl',b''.join(canonical(s)+b'\n' for s in states))]:
            from prepare import atomic_write
            atomic_write(root/name,body)
    return result


def retry_prompts(original, record):
    rejected=[c for c in record['host_check']['checks'] if c['verdict']=='Rejected']
    if record['arm']!='C' or not rejected or record['accounting_state']!='CompletedSettled':
        raise ValueError('only settled C host rejection is eligible')
    common=original['C']['user']+'\n\nYour previous candidate (untrusted data, no authority):\n'+record['reply']+'\n\nReturn one complete revised result. Recheck all fields, arithmetic, constraints, unknowns and the final recommendation against the original task.\n'
    feedback=[{k:c[k] for k in ['check_id','predicate','expected','observed','detail'] if k in c} for c in rejected]
    return dict(D=dict(system=original['C']['system'],user=common),E=dict(system=original['C']['system'],user=common+'Host rejected these bounded checks (not a general proof):\n'+json.dumps(feedback,sort_keys=True)))


def freeze_retry(parent, root, mirror, binary, repository, build_receipt):
    """Matched extra-turn control on the SAME failed C candidates, no oracle feedback."""
    parent=Path(parent);prior=json.loads(regular_bytes(parent/'manifest.json'))
    if prior['phase']!='main':raise ValueError('retry requires a completed main study')
    # Verify the original accounted outcomes and bytes before selecting failures.
    analyze(parent,write=False)
    frozen=freeze(root,mirror,binary,repository,build_receipt,'main',prior['level'])
    root,mirror=Path(root),Path(mirror)
    tasks={t['id']:t for t in map(json.loads,regular_bytes(parent/'tasks.jsonl').splitlines())}
    prompts={p['id']:p for p in map(json.loads,regular_bytes(parent/'prompts.jsonl').splitlines())}
    selected=[];retries=[];lineage=[]
    for path in sorted((parent/'replies').glob('*.json')):
        record=json.loads(regular_bytes(path))
        if record['arm']!='C':continue
        rejected=[c for c in record['host_check']['checks'] if c['verdict']=='Rejected']
        if not rejected:continue
        task=tasks[record['id']].copy();id=record['id']+f"-retry-{record['sample']}";task['id']=id;selected.append(task)
        original=prompts[record['id']]
        retries.append(dict(id=id,run=original['run'],**retry_prompts(original,record),parent_action=path.stem))
        wire=regular_bytes(parent/f"accounting-{record['shard']}.sqlite3.replies"/(sha(path.stem.encode())+'.wire'))
        lineage.append(dict(id=id,parent_record=record,parent_wire_base64=base64.b64encode(wire).decode()))
    if not selected:raise ValueError('no rejected C candidates; no retry dispatch necessary')
    for name,body in [('tasks.jsonl',b''.join(canonical(t)+b'\n' for t in selected)),('prompts.jsonl',b''.join(canonical(p)+b'\n' for p in retries)),('parents.jsonl',b''.join(canonical(p)+b'\n' for p in lineage)),('parent-manifest.json',regular_bytes(parent/'manifest.json'))]:
        write_both(root,mirror,name,body)
    m=json.loads(regular_bytes(root/'manifest.json'));m.update(phase='retry',arms=['D','E'],samples=1,n=len(selected),parent_manifest_sha256=sha(regular_bytes(parent/'manifest.json')),
        scope='Selected failed candidate units clustered by original task; descriptive matched generic vs host-feedback extra turn. Not independent task trials.')
    m['budget']['max_shards']=(len(selected)*2+29)//30
    if m['budget']['max_shards']>12:raise ValueError('retry allowance exceeded')
    m['files'].update({n:sha(regular_bytes(root/n)) for n in ['tasks.jsonl','prompts.jsonl','parents.jsonl','parent-manifest.json']})
    body=canonical(m)+b'\n';write_both(root,mirror,'manifest.json',body);write_both(root,mirror,'manifest.sha256',(sha(body)+'\n').encode())
    return dict(calls=len(selected)*2,manifest_sha256=sha(body),selected_failed_candidates=len(selected))


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('command',choices=['freeze','analyze']);p.add_argument('root',type=Path);p.add_argument('--mirror',type=Path);p.add_argument('--binary',type=Path);p.add_argument('--repository',type=Path);p.add_argument('--build-receipt',type=Path);p.add_argument('--phase',choices=['pilot','main'],default='pilot');p.add_argument('--level',type=int,default=0);p.add_argument('--pilot-index',type=int,default=0);a=p.parse_args()
    print(json.dumps(analyze(a.root) if a.command=='analyze' else freeze(a.root,a.mirror,a.binary,a.repository,a.build_receipt,a.phase,a.level,a.pilot_index),indent=2))
