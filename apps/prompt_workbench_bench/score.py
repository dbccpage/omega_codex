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
    from reporting import summarize as replay
    return replay(root)


if __name__=='__main__':
    import sys
    print(json.dumps(summarize(sys.argv[1]),indent=2))
