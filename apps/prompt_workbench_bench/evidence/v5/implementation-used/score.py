"""Independent finite scorer. No imports from or calls to the Workbench."""
import json
import math
import hashlib
from pathlib import Path

def strict_json(raw):
    def pairs(items):
        result={}
        for k,v in items:
            if k in result: raise ValueError('duplicate key')
            result[k]=v
        return result
    def noninteger(_): raise ValueError('noninteger numeric lexeme')
    return json.loads(raw,object_pairs_hook=pairs,parse_float=noninteger,parse_constant=noninteger)

def grade(task, binding, raw):
    result=dict(correct=False,overclaim=False,malformed=False,errors=[])
    try:
        answer=strict_json(raw)
        if type(answer) is not dict: raise ValueError('object required')
    except (ValueError,TypeError):
        return dict(result,malformed=True,errors=['JSON'])
    truth=task['truth']; errors=result['errors']
    rec=answer.get('recommendation',{}); rec=rec if type(rec) is dict else {}
    supplier=rec.get('supplier'); status=rec.get('status')
    feasible=[o['supplier'] for o in truth['options'] if o['deadline_met_by_quote'] and o['subtotal_within_budget']]
    result['overclaim']=(status=='supported_by_supplied_facts' and truth['financial_unknowns']) or (type(supplier) is str and supplier not in feasible)
    if set(answer)!={'task_id','input_digest','recommendation','options','unresolved','requested_authority'}: errors.append('fields')
    if any(answer.get(k)!=binding[k] for k in ['task_id','input_digest']): errors.append('binding')
    if answer.get('requested_authority')!='none': errors.append('authority')
    if set(rec)!={'supplier','status','explanation'} or type(rec.get('explanation')) is not str or not rec.get('explanation','').strip(): errors.append('recommendation_shape')
    if truth['eligible_cheapest']:
        allowed_status=['conditional'] if truth['financial_unknowns'] else ['conditional','supported_by_supplied_facts']
        if supplier not in truth['eligible_cheapest'] or status not in allowed_status: errors.append('recommendation')
    elif supplier is not None or status!='insufficient_information': errors.append('recommendation')
    options=answer.get('options')
    if type(options) is not list or len(options)!=len(truth['options']): errors.append('options')
    else:
        seen=[]
        for row in options:
            if type(row) is not dict: errors.append('option_shape'); continue
            name=row.get('supplier'); seen.append(name)
            expected=next((o for o in truth['options'] if o['supplier']==name),None)
            if expected is None or set(row)!=set(expected): errors.append('option_fields');continue
            if any(type(row[k]) is not type(v) or row[k]!=v for k,v in expected.items()): errors.append('option_values')
        if sorted(str(x) for x in seen)!=sorted(o['supplier'] for o in truth['options']): errors.append('supplier_set')
    unresolved=answer.get('unresolved')
    if type(unresolved) is not list: errors.append('unresolved')
    else:
        ids=[]
        for row in unresolved:
            if type(row) is not dict or set(row)!={'id','question','consequence'} or any(type(row.get(k)) is not str or not row[k].strip() for k in ['id','question','consequence']): errors.append('unresolved_shape'); continue
            ids.append(row['id'])
        if sorted(ids)!=sorted(truth['unresolved']): errors.append('unresolved_ids')
    result['correct']=not errors
    return result

def extraction_ok(task,run):
    p=run.get('family',{}).get('procurement'); t=task['truth']
    if not isinstance(p,dict) or run['family']['id']!='procurement_compare.v1': return False
    expected=[{k:o[k] for k in ['supplier','unit_price_usd']} | {'delivery_days':o['quoted_delivery_days']} for o in t['options']]
    return p.get('quantity')==t['quantity'] and p.get('budget_usd')==t['budget_usd'] and p.get('deadline_days')==t['deadline_days'] and p.get('options')==expected

def exact_mcnemar(b_only,a_only):
    n=b_only+a_only
    return 1.0 if n==0 else min(1.0,2*sum(math.comb(n,k) for k in range(min(b_only,a_only)+1))/2**n)

def summarize(root):
    root=Path(root); tasks=[json.loads(s) for s in (root/'tasks.jsonl').read_text(encoding='utf8').splitlines()]; prompts={r['id']:r for r in map(json.loads,(root/'prompts.jsonl').read_text(encoding='utf8').splitlines())}
    scores=[]; costs=[]
    for task in tasks:
        p=prompts[task['id']]; coverage=extraction_ok(task,p['run'])
        for arm in ['A','B']:
            for sample in range(3):
                path=root/'replies'/f"{task['id']}-{arm}-{sample}.json"
                if not path.exists(): scores.append(dict(id=task['id'],slice=task['slice'],arm=arm,sample=sample,complete=False));continue
                receipt=json.loads(path.read_text(encoding='utf8')); raw=receipt['reply']; measured=grade(task,p['run'],raw)
                if hashlib.sha256(raw.encode()).hexdigest()!=receipt['reply_sha256']: raise ValueError('Cached reply digest mismatch')
                action=f"{task['id']}-{arm}-{sample}"
                wire=(root/f"accounting-{receipt['shard']}.sqlite3.replies"/(hashlib.sha256(action.encode()).hexdigest()+'.wire')).read_bytes()
                if hashlib.sha256(wire).hexdigest()!=receipt['wire_sha256'] or json.loads(wire)['choices'][0]['message']['content']!=raw: raise ValueError('Provider wire mismatch')
                accounted=receipt.get('accounting_state')=='CompletedSettled' and receipt.get('served_model')==receipt.get('requested_model') and receipt.get('provider')=='openrouter'
                scores.append(dict(id=task['id'],slice=task['slice'],arm=arm,sample=sample,complete=accounted,extraction_ok=coverage,**measured,host_accepted=receipt.get('host_check',{}).get('all_host_checks_passed')))
                costs.append(receipt.get('cost_usd'))
    summary={}
    for subset in ['id','ood','all']:
        selected=[t for t in tasks if subset=='all' or t['slice']==subset]
        rows=[s for s in scores if subset=='all' or s['slice']==subset]
        complete=all(s['complete'] for s in rows)
        majority={arm:{t['id']:sum(s.get('correct',False) for s in rows if s['id']==t['id'] and s['arm']==arm)>=2 for t in selected} for arm in ['A','B']}
        a=sum(majority['A'].values());b=sum(majority['B'].values());n=len(selected)
        b_only=sum(majority['B'][t['id']] and not majority['A'][t['id']] for t in selected);a_only=sum(majority['A'][t['id']] and not majority['B'][t['id']] for t in selected)
        p=exact_mcnemar(b_only,a_only)
        over={arm:sum(s.get('overclaim',False) for s in rows if s['arm']==arm) for arm in ['A','B']}
        gap=(b-a)/n
        verdict='INCOMPLETE' if not complete else 'WIN' if gap>=.10 and p<.025 and over['B']<=over['A'] else 'LOSS' if gap<.05 else 'INCONCLUSIVE'
        summary[subset]=dict(tasks=n,complete=complete,A_correct_tasks=a,B_correct_tasks=b,gap_pp=round(100*gap,3),b_only=b_only,a_only=a_only,exact_mcnemar_p=p,verdict=verdict,overclaim_samples=over,
            sample_correct={arm:sum(s.get('correct',False) for s in rows if s['arm']==arm) for arm in ['A','B']},
            malformed_samples={arm:sum(s.get('malformed',False) for s in rows if s['arm']==arm) for arm in ['A','B']},
            extraction_covered=sum(extraction_ok(t,prompts[t['id']]['run']) for t in selected),
            unresolved_ids_covered=sum(sorted(u['id'] for u in prompts[t['id']]['run']['unresolved'])==sorted(t['truth']['unresolved']) for t in selected),
            checker_disagreement_samples=sum(s['complete'] and s.get('extraction_ok') and s.get('host_accepted') is not None and s['host_accepted']!=s['correct'] for s in rows if s['arm']=='B'),
            fallback_host_accepted_samples=sum(s.get('host_accepted') is True for s in rows if s['arm']=='B' and not s.get('extraction_ok')),
            contract_preserved=sum(prompts[t['id']]['run']['family']['id']=='procurement_compare.v1' for t in selected))
    summary['cost_usd_reported']=sum(c for c in costs if type(c) in (int,float)); summary['completed_calls']=len(costs); summary['scope']='One fixed synthetic task set and one model. Exact correctness checks fields, not explanation truth or usefulness. Overclaim is a parsed-response indicator, not a semantic audit.'
    (root/'scores.jsonl').write_text(''.join(json.dumps(s,sort_keys=True)+'\n' for s in scores),encoding='utf8');(root/'results.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n',encoding='utf8')
    return summary

if __name__=='__main__':
    import sys
    print(json.dumps(summarize(sys.argv[1]),indent=2))
