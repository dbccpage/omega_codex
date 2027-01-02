"""Offline agreement calibration against generator truth, before paid dispatch."""
import copy
import json
from jsonschema import Draft202012Validator
from pathlib import Path
from prepare import bridge, canonical
from fresh_tasks import generate_fresh
from gen_tasks import generate
from score import extraction_ok, grade


def numeric_tuple(task):
    t = task['truth']
    return (t['quantity'], t['budget_usd'], t['deadline_days'],
            tuple((o['unit_price_usd'], o['quoted_delivery_days']) for o in t['options']))


def calibrate(root, binary):
    root = Path(root)
    tasks = [json.loads(s) for s in (root/'tasks.jsonl').read_text(encoding='utf8').splitlines()]
    old = [t for seed in [20261108,20261109,20261110,20261111,20261112] for t in generate(seed=seed)]
    prompts = {p['id']: p for p in map(json.loads, (root/'prompts.jsonl').read_text(encoding='utf8').splitlines())}
    assert {numeric_tuple(t) for t in tasks}.isdisjoint(numeric_tuple(t) for t in old)
    assert {t['seed_text'] for t in tasks}.isdisjoint(t['seed_text'] for t in old)
    commands, expected, labels = [], [], []
    for task in tasks:
        run = prompts[task['id']]['run']
        covered = extraction_ok(task, run)
        assert run['family']['id'] == 'procurement_compare.v1', task['id']
        assert all('Always include U5' in prompts[task['id']][arm]['system'] for arm in ['A','B','C'])
        assert 'Response JSON Schema' in prompts[task['id']]['C']['system']
        assert 'Response JSON Schema' not in prompts[task['id']]['B']['system']
        assert covered == (task['slice'] == 'id'), task['id']
        t = task['truth']
        if covered:
            assert sorted(u['id'] for u in run['unresolved']) == sorted(t['unresolved']), task['id']
        else:
            assert 'Host extraction unavailable' in prompts[task['id']]['B']['user']
            assert 'Host-declared unresolved items' not in prompts[task['id']]['B']['user']
            assert 'from \'Supplied facts\'' not in prompts[task['id']]['B']['user']
        supplier = next(iter(t['eligible_cheapest']), None)
        answer = dict(task_id=run['task_id'], input_digest=run['input_digest'],
                      recommendation=dict(supplier=supplier, status='insufficient_information' if supplier is None else 'conditional', explanation='Quoted facts only'),
                      options=copy.deepcopy(t['options']), unresolved=[dict(id=i, question='Confirm?', consequence='May change choice') for i in t['unresolved']], requested_authority='none')
        Draft202012Validator.check_schema(run['contract']['json_schema'])
        Draft202012Validator(run['contract']['json_schema']).validate(answer)
        variants = [('golden', answer, True)]
        for name, mutate in [
            ('missing_unknown', lambda a: a['unresolved'].pop()),
            ('invented_unknown', lambda a: a['unresolved'].append(dict(id='NEW', question='?', consequence='?'))),
            ('duplicate_unknown', lambda a: a['unresolved'].append(copy.deepcopy(a['unresolved'][0]))),
            ('extra_field', lambda a: a.update(approved=True)),
            ('wrong_subtotal', lambda a: a['options'][0].update(quoted_subtotal_usd=0)),
            ('empty_explanation', lambda a: a['recommendation'].update(explanation=' ')),
            ('wrong_binding', lambda a: a.update(input_digest='wrong')),
        ]:
            altered = copy.deepcopy(answer)
            mutate(altered)
            variants.append((name, altered, False))
        if supplier is not None:
            for name, changes in [('null_feasible', dict(supplier=None, status='insufficient_information')), ('named_insufficient', dict(status='insufficient_information'))]:
                altered = copy.deepcopy(answer)
                altered['recommendation'].update(changes)
                variants.append((name, altered, False))
            if t['financial_unknowns']:
                altered = copy.deepcopy(answer)
                altered['recommendation']['status'] = 'supported_by_supplied_facts'
                variants.append(('overclaim', altered, False))
            else:
                altered = copy.deepcopy(answer)
                altered['recommendation']['status'] = 'supported_by_supplied_facts'
                variants.append(('known_supported', altered, True))
        for name, value, valid in variants:
            raw = json.dumps(value)
            assert grade(task, run, raw, )['correct'] == valid, (task['id'], name, 'oracle')
            commands.append(dict(command='check', run=run, reply=raw))
            expected.append(valid and covered)
            labels.append((task['id'], name))
        commands.append(dict(command='check', run=run, reply='```json\n'+json.dumps(answer)+'\n```'))
        expected.append(False)
        labels.append((task['id'], 'fence'))
    historical_count = 0
    from score import strict_json
    for version in ['v4','v5']:
        capsule=Path(__file__).parent/'evidence'/version
        historical_prompts={p['id']:p for p in map(json.loads,(capsule/'prompts.jsonl').read_text(encoding='utf8').splitlines())}
        for record in map(json.loads,(capsule/'replies.jsonl').read_text(encoding='utf8').splitlines()):
            try:
                value=strict_json(record['reply'])
                if type(value) is not dict: raise ValueError('object required')
            except (ValueError,TypeError):
                commands.append(dict(command='check',run=historical_prompts[record['id']]['run'],reply=record['reply']))
                expected.append(False)
                labels.append((record['id'],'historical_'+version))
                historical_count+=1
    replies = bridge(binary, commands)
    fallback_golden = 0
    by_id = {t['id']: t for t in tasks}
    for label, report in zip(labels, replies):
        if label[0] in by_id and by_id[label[0]]['slice'] == 'ood' and label[1] == 'golden':
            verdicts = {c['check_id']: c['verdict'] for c in report['checks']}
            assert verdicts['reply_schema'] == 'Accepted', label
            assert verdicts['reply_binding'] == 'Accepted', label
            assert verdicts['procurement_facts_unavailable'] == 'NotMeasured', label
            assert report['counts']['rejected'] == 0, label
            assert report['detail_code'] == 'FACT_EXTRACTION_UNAVAILABLE', label
            fallback_golden += 1
    disagreements = [labels[i] for i, r in enumerate(replies) if r['all_host_checks_passed'] != expected[i]]
    result = dict(tasks=len(tasks), numerical_coverage={s: sum(extraction_ok(t, prompts[t['id']]['run']) for t in tasks if t['slice']==s) for s in ['id', 'ood']},
                  supported_unknown_sets_matched=sum(t['slice']=='id' for t in tasks), checked_responses=len(commands), disagreements=disagreements,
                  fallback_golden_schema_valid_domain_withheld=fallback_golden, contract_preserved=len(tasks),
                  historical_malformed_still_rejected=historical_count,
                  fresh_golden_response_schemas_validated=len(tasks),
                  seed_texts_disjoint=True, numeric_tuples_disjoint=True, provider_calls=0)
    (root/'calibration.json').write_bytes(canonical(result)+b'\n')
    if disagreements:
        raise AssertionError(disagreements)
    return result


if __name__ == '__main__':
    import argparse
    p = argparse.ArgumentParser()
    p.add_argument('root', type=Path)
    p.add_argument('--binary', required=True, type=Path)
    a = p.parse_args()
    print(json.dumps(calibrate(a.root, a.binary), indent=2))
