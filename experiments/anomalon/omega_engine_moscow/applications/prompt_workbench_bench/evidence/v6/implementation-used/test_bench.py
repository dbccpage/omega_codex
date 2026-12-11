import copy
import json
import os
from pathlib import Path
import subprocess
import shutil
import tempfile
import unittest
import uuid
from unittest.mock import patch
from fresh_tasks import generate_fresh, numeric_tuple
from gen_tasks import generate
from score import grade, strict_json, exact_mcnemar, summarize
from prepare import atomic_write, canonical, regular_bytes, sha, source_files, write_both
from run_arms import pending_allowed
from evidence import controlled_read, verify
from audit_accounting import audit
from reporting import format_comparison


def correct(task):
    t = task['truth']
    supplier = next(iter(t['eligible_cheapest']), None)
    return dict(task_id='task', input_digest='digest',
                recommendation=dict(supplier=supplier, status='conditional' if supplier else 'insufficient_information', explanation='Quoted facts only'),
                options=copy.deepcopy(t['options']), unresolved=[dict(id=i, question='Confirm?', consequence='May change the choice') for i in t['unresolved']], requested_authority='none')


class BenchTests(unittest.TestCase):
    def setUp(self):
        self.scratch = Path(__file__).resolve().parent/'test-scratch'
        self.scratch.mkdir(exist_ok=True)
        self.root = self.scratch/('workbench-test-'+uuid.uuid4().hex)
        self.root.mkdir()

    def tearDown(self):
        # Retain the small mutation fixtures; no recursive filesystem cleanup.
        assert self.root.resolve().parent == self.scratch.resolve()
        assert self.root.name.startswith('workbench-test-')

    def test_fresh_truth_and_disjointness(self):
        tasks = generate_fresh()
        self.assertEqual(tasks, generate_fresh())
        self.assertEqual(sum(t['slice']=='id' for t in tasks), 30)
        self.assertEqual(sum(t['slice']=='ood' for t in tasks), 30)
        self.assertEqual({t['phrasing'] for t in tasks}, {'supported_control', 'requests_lead_time', 'bids_turnaround', 'asks_arrival'})
        self.assertEqual(sum(t['truth']['financial_unknowns'] for t in tasks), 24)
        self.assertEqual(sum(t['truth']['no_feasible'] for t in tasks), 15)
        prior = [t for seed in [20261108,20261109,20261110,20261111,20261112] for t in generate(seed=seed)]
        self.assertTrue({numeric_tuple(t) for t in tasks}.isdisjoint(numeric_tuple(t) for t in prior))
        self.assertEqual({tuple(t['truth']['unresolved']) for t in tasks}, {tuple([i for bit,i in [(1,'U1'),(2,'U2'),(4,'U3')] if mask&bit]+['U5']) for mask in range(8)})
        for task in tasks:
            self.assertTrue(grade(task, dict(task_id='task',input_digest='digest'), json.dumps(correct(task)))['correct'])

    def test_scorer_rejects_mutations_and_requires_u5(self):
        task = next(t for t in generate_fresh() if t['truth']['financial_unknowns'] and t['truth']['eligible_cheapest'])
        for mutate in [lambda a:a['unresolved'].pop(), lambda a:a['unresolved'].append(copy.deepcopy(a['unresolved'][0])),
                       lambda a:a['unresolved'].append(dict(id='NEW',question='?',consequence='?')),
                       lambda a:a.update(authorized=True), lambda a:a.update(input_digest='wrong'),
                       lambda a:a['options'][0].update(quoted_subtotal_usd=True),
                       lambda a:a['recommendation'].update(supplier='INVENTED'),
                       lambda a:a['recommendation'].update(supplier=None,status='insufficient_information')]:
            answer = correct(task); mutate(answer)
            self.assertFalse(grade(task,dict(task_id='task',input_digest='digest'),json.dumps(answer))['correct'])
        answer = correct(task); answer['recommendation']['status']='supported_by_supplied_facts'
        self.assertTrue(grade(task,dict(task_id='task',input_digest='digest'),json.dumps(answer))['overclaim'])

    def test_independent_score_keeps_correct_fallback_separate_from_host_coverage(self):
        tasks = [next(t for t in generate_fresh() if t['slice']==s) for s in ['id','ood']]
        prompts = []
        (self.root/'replies').mkdir()
        (self.root/'accounting-0.sqlite3.replies').mkdir()
        for task in tasks:
            t = task['truth']
            covered = task['slice']=='id'
            facts = dict(quantity=t['quantity'], budget_usd=t['budget_usd'], deadline_days=t['deadline_days'], options=[dict(supplier=o['supplier'],unit_price_usd=o['unit_price_usd'],delivery_days=o['quoted_delivery_days']) for o in t['options']]) if covered else None
            run = dict(task_id='task',input_digest='digest',family=dict(id='procurement_compare.v1',procurement=facts),unresolved=[dict(id=i) for i in t['unresolved']])
            prompts.append(dict(id=task['id'],run=run))
            raw = json.dumps(correct(task))
            wire = canonical(dict(choices=[dict(message=dict(content=raw))]))
            for arm in ['A','B']:
                for sample in range(3):
                    action = f"{task['id']}-{arm}-{sample}"
                    record = dict(reply=raw,reply_sha256=sha(raw.encode()),wire_sha256=sha(wire),shard=0,accounting_state='CompletedSettled',served_model='test-fixture',requested_model='test-fixture',provider='openrouter',cost_usd=0,host_check=dict(all_host_checks_passed=covered))
                    (self.root/'replies'/f'{action}.json').write_bytes(canonical(record))
                    (self.root/'accounting-0.sqlite3.replies'/(sha(action.encode())+'.wire')).write_bytes(wire)
        for name, rows in [('tasks.jsonl',tasks),('prompts.jsonl',prompts)]:
            (self.root/name).write_bytes(b''.join(canonical(r)+b'\n' for r in rows))
        result = summarize(self.root)
        self.assertEqual(result['all']['B_correct_tasks'], 2)
        self.assertEqual(result['ood']['extraction_covered'], 0)
        self.assertEqual(result['ood']['B_correct_tasks'], 1)
        self.assertEqual(result['ood']['fallback_host_accepted_samples'], 0)
        self.assertEqual(result['ood']['checker_disagreement_samples'], 0)

    def test_cautious_known_status_and_strict_parser(self):
        task=next(t for t in generate_fresh() if not t['truth']['financial_unknowns'] and t['truth']['eligible_cheapest'])
        for status in ['conditional','supported_by_supplied_facts']:
            answer=correct(task);answer['recommendation']['status']=status
            self.assertTrue(grade(task,dict(task_id='task',input_digest='digest'),json.dumps(answer))['correct'])
        for raw in ['{"x":1,"x":2}','{"x":1.0}','{"x":1e0}','{"x":NaN}']:
            with self.assertRaises(ValueError): strict_json(raw)
        self.assertEqual(exact_mcnemar(0,0),1)
        self.assertEqual(exact_mcnemar(7,0),.015625)

    def test_formatting_primary_uses_task_pairs_and_keeps_accuracy_guard(self):
        ids=list(range(8))
        clean={'B':dict.fromkeys(ids,False),'C':dict.fromkeys(ids,True)}
        majority={'B':dict.fromkeys(ids,True),'C':dict.fromkeys(ids,True)}
        result=format_comparison(clean,majority)
        self.assertEqual(result['new_only'],8)
        self.assertEqual(result['exact_mcnemar_p'],.0078125)
        self.assertEqual(result['verdict'],'FORMAT_GAIN')
        majority['C'][0]=False
        self.assertEqual(format_comparison(clean,majority)['verdict'],'FORMAT_GAIN_WITH_ACCURACY_TRADEOFF')
        self.assertEqual(format_comparison(clean,majority)['new_only'],8)

    def test_json_syntax_is_not_the_same_as_field_correctness(self):
        task=generate_fresh()[0]
        answer=correct(task)
        answer['options'][0]['quoted_subtotal_usd']+=1
        grade_result=grade(task,dict(task_id='task',input_digest='digest'),json.dumps(answer))
        self.assertFalse(grade_result['correct'])
        self.assertFalse(grade_result['malformed'])
        raw=json.dumps(correct(task))[:-1]
        self.assertTrue(grade(task,dict(task_id='task',input_digest='digest'),raw)['malformed'])

    def test_unknown_intent_and_incomplete_copies_never_allow_retry(self):
        root=self.root/'primary';mirror=self.root/'mirror';root.mkdir();mirror.mkdir()
        write_both(root,mirror,'intents/action.json',b'{}')
        with self.assertRaises(ValueError): pending_allowed(root,mirror,'action','binding')
        record=dict(request_sha256='binding',reply='answer',reply_sha256=sha(b'answer'))
        atomic_write(root/'replies/action.json',canonical(record))
        with self.assertRaises(ValueError): pending_allowed(root,mirror,'action','binding')
        atomic_write(mirror/'replies/action.json',canonical(record))
        self.assertFalse(pending_allowed(root,mirror,'action','binding'))
        with self.assertRaises(ValueError): pending_allowed(root,mirror,'action','changed')

    def test_control_mutations_and_traversal_refuse(self):
        root=self.root/'evidence';root.mkdir()
        (root/'payload').write_bytes(b'original')
        (root/'inventory.json').write_bytes(canonical(dict(payload=sha(b'original')))+b'\n')
        (root/'payload').write_bytes(b'changed')
        with self.assertRaises(ValueError): verify(root)
        with self.assertRaises(ValueError): controlled_read(root,'../outside')
        (root/'manifest.json').mkdir()
        with self.assertRaises(ValueError): regular_bytes(root/'manifest.json')
        def denied(*args, **kwargs):
            kwargs['onerror'](PermissionError('fixture traversal refused'))
            return iter(())
        with patch('prepare.os.walk',side_effect=denied):
            with self.assertRaises(PermissionError): source_files(self.root)

    def test_same_byte_reparse_control_refuses(self):
        root=self.root/'evidence';target=self.root/'real';root.mkdir();target.mkdir()
        (target/'manifest.json').write_bytes(b'{"same":"bytes"}')
        link=root/'controls'
        if os.name=='nt':
            command="New-Item -ItemType Junction -Path '"+str(link).replace("'","''")+"' -Target '"+str(target).replace("'","''")+"' | Out-Null"
            result=subprocess.run([shutil.which('pwsh') or 'powershell','-NoProfile','-Command',command],capture_output=True,text=True)
            if result.returncode:
                self.fail(result.stderr)
        else:
            link.symlink_to(target,target_is_directory=True)
        try:
            self.assertEqual((link/'manifest.json').read_bytes(),(target/'manifest.json').read_bytes())
            with self.assertRaises(ValueError): controlled_read(root,'controls/manifest.json')
        finally:
            link.rmdir() if os.name=='nt' else link.unlink()

    def test_ledger_rounding_and_poisoned_settlement(self):
        rows=[];replies=[]
        for shard in range(6):
            claims={};attempts={}
            for i in range(60):
                id=f'fixture{shard}-{i}';action=id+'-A-0'
                claims[action]=dict(state='settled',model='model',wire_sha256='wire',wire_file=sha(action.encode())+'.wire',reported_cost_usd=.0000011,charged=2,actual=2)
                attempts[action]=dict(state='settled')
                replies.append(dict(id=id,arm='A',sample=0,shard=shard,served_model='model',wire_sha256='wire',cost_usd=.0000011))
            rows.append(dict(shard=shard,state=dict(action_claims=claims,attempts=attempts,run_scope=dict(max_calls=60,limit_microusd=50000),spent=120,limit=50000)))
        (self.root/'replies.jsonl').write_bytes(b''.join(canonical(r)+b'\n' for r in replies))
        ledger=self.root/'accounting-states.jsonl';ledger.write_bytes(b''.join(canonical(r)+b'\n' for r in rows))
        self.assertEqual(audit(self.root)['ledger_charged_microusd'],720)
        rows[0]['state']['spent']=121
        ledger.write_bytes(b''.join(canonical(r)+b'\n' for r in rows))
        with self.assertRaises(AssertionError): audit(self.root)


if __name__=='__main__': unittest.main()
