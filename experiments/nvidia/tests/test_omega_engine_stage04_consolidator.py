import random, copy
from pathlib import Path
import pytest
from omega_engine.state import load_state, dump_state
from omega_engine.consolidator import validate_consolidation, REFUSAL_CODES
from omega_engine.errors import Refusal, dump_yaml
EXAMPLES=Path(__file__).resolve().parents[1]/"omega_engine/examples"
def prev(): return load_state(EXAMPLES/"state.yaml")
def good_dict():
    d=prev().to_dict(); d["round_id"]=6; d["budget"]["spent_calls"]=4; return d
def test_valid_consolidation_fenced_and_raw():
    assert validate_consolidation(prev(),"```yaml\n"+dump_yaml(good_dict())+"```").round_id==6
    assert validate_consolidation(prev(),dump_yaml(good_dict())).round_id==6
def test_antibody_cap_and_duplicate_dead_end():
    d=good_dict(); d["stage_antibodies"]={"opposer":["AB001","AB010"]}
    with pytest.raises(Refusal) as e: validate_consolidation(prev(),dump_yaml(d),antibody_cap=1)
    assert e.value.code=="ANTIBODY_CAP_EXCEEDED"
    d=good_dict(); d["dead_ends"].append({"id":"DE2","text":"  lookup TABLE keyed by path pair. ","reason":"again"})
    with pytest.raises(Refusal) as e: validate_consolidation(prev(),dump_yaml(d))
    assert e.value.code=="DUPLICATE_DEAD_END"
def test_duplicate_operon_and_budget_monotone():
    d=good_dict(); d["operons"].append({"id":"OP2","text":d["operons"][0]["text"],"source":"x"})
    with pytest.raises(Refusal) as e: validate_consolidation(prev(),dump_yaml(d))
    assert e.value.code=="DUPLICATE_OPERON"
    d=good_dict(); d["budget"]["spent_calls"]=0; p=prev(); p.budget.spent_calls=3
    with pytest.raises(Refusal) as e: validate_consolidation(p,dump_yaml(d))
    assert e.value.code=="BUDGET_NOT_MONOTONE"
def test_fuzz_malformed_output_never_crashes_or_repairs():
    rng=random.Random(20261224)
    valid=dump_yaml(good_dict())
    cases=[]
    for i in range(300):
        kind=i%5
        if kind==0: cases.append(valid[:rng.randrange(len(valid))])
        elif kind==1:
            s=list(valid)
            for _ in range(rng.randrange(1,8)):
                if s: s[rng.randrange(len(s))]=rng.choice("{}[]:#-0123ab \n")
            cases.append("".join(s))
        elif kind==2:
            d=copy.deepcopy(good_dict())
            key=rng.choice(list(d)); d[key]=rng.choice([None,3,"x",[],{},True,1.5])
            cases.append(dump_yaml(d))
        elif kind==3: cases.append(rng.choice(["","   ","```yaml\n```","- just\n- a\n- list","42","null"]))
        else:
            d=copy.deepcopy(good_dict())
            d["antibodies"]=rng.choice([[{"id":"AB001"}],[{"id":"AB001","definition":"AB001"}],[{"id":"AB001","definition":""}]])
            cases.append(dump_yaml(d))
    ok=refused=0
    for c in cases:
        try:
            validate_consolidation(prev(),c); ok+=1
        except Refusal as e:
            refused+=1
            assert e.code in REFUSAL_CODES, e.code
        # any other exception propagates and fails the test: zero unhandled crashes
    assert refused>200  # fuzz actually bites
