import copy
from pathlib import Path
import pytest
from omega_engine.state import load_state, load_state_text, dump_state, validate_state_dict, is_well_formed
from omega_engine.errors import Refusal
EXAMPLES=Path(__file__).resolve().parents[1]/"omega_engine/examples"
def base(): return load_state(EXAMPLES/"state.yaml").to_dict()
def test_round_trip_identity():
    s=load_state(EXAMPLES/"state.yaml")
    assert load_state_text(dump_state(s)).to_dict()==s.to_dict()
def test_bare_ab_reference_fails():
    d=base(); d["operons"][0]["text"]="violates AB999 silently"
    with pytest.raises(Refusal) as e: validate_state_dict(d)
    assert e.value.code=="BARE_AB_REFERENCE"
def test_defined_ab_reference_ok():
    d=base(); d["operons"][0]["text"]="checked against AB001 in scope"
    assert is_well_formed(d)
def test_bare_id_definition_fails():
    d=base(); d["antibodies"][0]["definition"]="AB001"
    with pytest.raises(Refusal) as e: validate_state_dict(d)
    assert e.value.code=="BARE_ANTIBODY_DEFINITION"
def test_bool_is_not_int():
    d=base(); d["budget"]["max_calls"]=True
    with pytest.raises(Refusal): validate_state_dict(d)
    d=base(); d["round_id"]=True
    with pytest.raises(Refusal): validate_state_dict(d)
def test_unknown_key_and_duplicate_id_and_budget():
    d=base(); d["surprise"]=1
    with pytest.raises(Refusal) as e: validate_state_dict(d)
    assert e.value.code=="UNKNOWN_KEY"
    d=base(); d["operons"].append(dict(d["operons"][0]))
    with pytest.raises(Refusal) as e: validate_state_dict(d)
    assert e.value.code=="DUPLICATE_ID"
    d=base(); d["budget"]["spent_calls"]=d["budget"]["max_calls"]+1
    with pytest.raises(Refusal) as e: validate_state_dict(d)
    assert e.value.code=="BUDGET_EXCEEDED"
def test_ill_formed_negative_controls():
    for mutate in [
        lambda d: d.update(prompt=3),
        lambda d: d["portfolio"].update(alien_wildcard="NOPE"),
        lambda d: d["portfolio"].update(coupler="OP1"),  # duplicate across slots
        lambda d: d["antibodies"].append({"id":"AB001","definition":"dup"}),
        lambda d: d.update(stage_antibodies={"opposer":["AB777"]}),
    ]:
        d=base(); mutate(d); assert not is_well_formed(d)
