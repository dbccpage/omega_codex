import pytest
from omega_engine.opposition import parse_opposition, blind_view, adjudicate, parse_disposition
from omega_engine.state import Antibody
from omega_engine.errors import Refusal
ASSERT_ONLY="1. **Reject.** This is obviously a lookup table.\n2. **Keep.** The rest is fine."
WITNESS="1. **Reject.** Counter-witness below.\nWITNESS: rational: 1/2 + 1/3 != 5/6 with x=1"
TRUE_WITNESS="1. **Reject.** Arithmetic defect.\nWITNESS: rational: (1/2 + 1/3) == 5/6"
KEEP="1. **Keep.** No defect found."
def test_parse_numbered_keep_reject():
    items=parse_opposition(ASSERT_ONLY)
    assert [i["verdict"] for i in items]==["Reject","Keep"]
def test_assertion_only_reject_has_no_effect():
    r=adjudicate([ASSERT_ONLY,KEEP],"PASS")
    assert r["effective_reject"] is False
    assert r["host_disposition"]=="ACCEPT" and r["terminal"]=="VERIFIED"
    assert r["assertion_only_rejects"]==1
def test_false_witness_has_no_effect():
    r=adjudicate([WITNESS,KEEP],"PASS")
    assert r["effective_reject"] is False and r["terminal"]=="VERIFIED"
def test_true_witness_obstructs():
    r=adjudicate([TRUE_WITNESS,KEEP],"PASS",woland_text="DISPOSITION: ACCEPT")
    assert r["effective_reject"] is True
    assert r["host_disposition"]=="REJECT" and r["terminal"]=="OPEN_OBSTRUCTION"
    assert r["woland_disposition"]=="ACCEPT" and r["disagreement"] is True  # recorded, never overrides
def test_two_opposers_enforced():
    with pytest.raises(Refusal) as e: adjudicate([KEEP],"PASS")
    assert e.value.code=="TOO_FEW_OPPOSERS"
def test_blind_view_absences_and_cap():
    abs_=[Antibody(f"AB{i:03d}",f"definition number {i} text") for i in range(8)]
    view=blind_view("candidate body",{"verdict":"PASS"},abs_,max_antibodies=3,
                    forbidden=["constructor-model-x","other opposer secret"])
    assert "definition number 0" in view and "definition number 3" not in view
    assert "constructor-model-x" not in view and "other opposer secret" not in view
    with pytest.raises(Refusal) as e:
        blind_view("leaked constructor-model-x",{},abs_,forbidden=["constructor-model-x"])
    assert e.value.code=="BLIND_VIEW_LEAK"
def test_witness_evaluator_adversarial():
    from omega_engine.verifiers import check_rational_claim
    for bad in ["__import__('os') == 1","x.__class__ == 1","open('f') == 1","[1][0] == 1","1.5 == 3/2","2**1000 == 2"]:
        with pytest.raises(Refusal): check_rational_claim(bad)
    assert check_rational_claim("x/2 == 1/4 with x=1/2")
def test_disposition_parse():
    assert parse_disposition("closing.\nDISPOSITION: REJECT")=="REJECT"
    with pytest.raises(Refusal): parse_disposition("I accept this.")
