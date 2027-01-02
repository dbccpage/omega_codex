import copy
import json
import unittest
from hard_tasks import generate, MAIN_SEED, PILOT_SEEDS
from hard_study import golden, retry_prompts, admit_calibration
from score import grade, strict_json


class HardTests(unittest.TestCase):
    def test_freshness_composition_and_independent_arithmetic(self):
        groups=[generate(seed,60,level) for seed,level in zip(PILOT_SEEDS+[MAIN_SEED],[0,1,2,2])]
        sets=[{t['seed_text'] for t in g} for g in groups]
        for i,group in enumerate(sets):
            for other in sets[i+1:]:self.assertTrue(group.isdisjoint(other))
        for tasks in groups:
            self.assertEqual(sum(not t['truth']['eligible_cheapest'] for t in tasks),33)
            self.assertEqual(sum(t['truth']['financial_unknowns'] for t in tasks),48)
            for t in tasks:
                self.assertIn(len(t['truth']['options']),[4,5,6])
                self.assertIn(t['budget_margin'],['clear','tight'])
                a=golden(t,dict(task_id='t',input_digest='d'))
                self.assertTrue(grade(t,a,json.dumps(a))['correct'])
                for o in t['truth']['options']:
                    self.assertEqual(o['quantity']*o['unit_price_cents'],o['quoted_subtotal_cents'])

    def test_margin_mix_is_predeclared_and_keeps_task_rules(self):
        for level,percent in enumerate([25,40,20]):
            tasks=generate(PILOT_SEEDS[level],60,level)
            self.assertEqual(sum(t['budget_margin']=='clear' for t in tasks),48)
            self.assertEqual(sum(t['hard_deadline_mode']=='multiple' for t in tasks),percent*60//100)
            lo,hi=[(12,99),(60,199),(147,487)][level]
            self.assertTrue(all(lo<=t['truth']['quantity']<=hi for t in tasks))

    def test_strict_unchanged_oracle_rejects_tiers_units_types_and_authority(self):
        t=next(t for t in generate(MAIN_SEED) if t['truth']['eligible_cheapest'])
        binding=dict(task_id='t',input_digest='d');good=golden(t,binding)
        for key,value in [('applied_tier_min_quantity',True),('unit_price_cents',1.0),('quoted_subtotal_cents',0),('deadline_met_by_quote',0)]:
            a=copy.deepcopy(good);a['options'][0][key]=value
            self.assertFalse(grade(t,binding,json.dumps(a))['correct'])
        for change in [lambda a:a['recommendation'].update(supplier='Invented'),lambda a:a.update(requested_authority='buy'),lambda a:a['unresolved'].pop(),lambda a:a['options'][0].update(unit_price_usd=100)]:
            a=copy.deepcopy(good);change(a);self.assertFalse(grade(t,binding,json.dumps(a))['correct'])
        for raw in ['{"x":1,"x":2}','{"x":1e0}','{"x":1.0}']:
            with self.assertRaises(ValueError):strict_json(raw)


class AdmissionTests(unittest.TestCase):
    def test_selection_uses_only_a_b_and_integer_ties(self):
        phases=[dict(manifest_sha256=str(i),results=dict(phase='pilot',tasks=20,level=i,majority_correct=dict(A=a,B=b,C=c))) for i,(a,b,c) in enumerate([(11,10,0),(8,11,20),(15,12,0)])]
        self.assertEqual(admit_calibration(phases)['level'],0)
        phases[0]['results']['majority_correct']['C']=20
        phases[2]['results']['majority_correct']['C']=20
        self.assertEqual(admit_calibration(phases)['level'],0)
        phases[0]['results']['majority_correct']['B']=18
        self.assertEqual(admit_calibration(phases)['level'],2)
        phases[2]['results']['majority_correct']['A']=7
        with self.assertRaises(ValueError):admit_calibration(phases)


class RetryTests(unittest.TestCase):
    def test_feedback_uses_actual_rejected_checks_and_matched_candidate(self):
        original={'C':{'system':'frozen system','user':'supplied seed'}}
        record=dict(arm='C',accounting_state='CompletedSettled',reply='untrusted candidate',host_check=dict(checks=[
            dict(verdict='Rejected',check_id='subtotal.A',predicate='multiply supplied figures',expected=42,observed=41,detail='wrong total'),
            dict(verdict='NotMeasured',check_id='semantic_truth',expected='must not be fed')]))
        pair=retry_prompts(original,record)
        self.assertEqual(pair['D']['system'],pair['E']['system'])
        self.assertTrue(pair['E']['user'].startswith(pair['D']['user']))
        self.assertIn(record['reply'],pair['D']['user'])
        self.assertNotIn('42',pair['D']['user'])
        self.assertIn('subtotal.A',pair['E']['user'])
        self.assertNotIn('must not be fed',pair['E']['user'])
        record['accounting_state']='Unknown'
        with self.assertRaises(ValueError):retry_prompts(original,record)
        record['accounting_state']='CompletedSettled';record['host_check']['checks']=[]
        with self.assertRaises(ValueError):retry_prompts(original,record)


if __name__=='__main__':unittest.main()
