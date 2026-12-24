"""Sections 01-12 regression controls (2026-12-24 review). Synthetic only."""
import os
from fractions import Fraction
from pathlib import Path
import pytest
from omega_engine.controller import BudgetAccountant
from omega_engine.errors import Refusal, ProviderFailure, load_yaml_text
from omega_engine.opposition import adjudicate, classify_witness
from omega_engine.roster import parse_roster, RoutingProvider
from omega_engine.state import load_state, validate_state_dict
from omega_engine.verifiers import (AlgebraicChecker, IdentityChecker, LeanChecker,
    RationalClaimChecker, RationalIdentityChecker, VerificationRequest)
EXAMPLES=Path(__file__).resolve().parents[1]/"omega_engine/examples"
TRUE="(x+1)**2 == x**2 + 2*x + 1"; FALSE="(x+1)**2 == x**2 + 1"
def test_01_02_bound_request_substitution_refused():
    c=RationalIdentityChecker()
    req=c.request("C1",{"kind":"rational_identity","statement":FALSE},
                  {"kind":"rational_identity","statement":"1 == 1"})
    r=c.check(req)  # true unrelated witness for false target
    assert r.verdict=="FAIL" and r.rejection_class=="INVALID_WITNESS"
    req=c.request("C1",{"kind":"rational_identity","statement":FALSE},
                  {"kind":"rational_identity","statement":FALSE})
    r=c.check(req)
    assert r.verdict=="FAIL" and r.outcome=="IDENTITY_REFUTED" and r.rejection_class is None
    req=c.request("C1",{"kind":"rational_identity","statement":TRUE},None)
    assert c.check(req).rejection_class=="MALFORMED_WITNESS"
    # result does not bind a different request (claim id substitution)
    good=c.check(c.request("C1",{"kind":"rational_identity","statement":TRUE},
                           {"kind":"rational_identity","statement":TRUE}))
    other=c.request("C2",{"kind":"rational_identity","statement":TRUE},
                    {"kind":"rational_identity","statement":TRUE})
    assert good.binds(other) is False
    # checker identity/config mismatch: request minted for another checker
    forged=VerificationRequest("C1",{"kind":"rational_identity","statement":TRUE},
        {"kind":"rational_identity","statement":TRUE},"identity_synthetic","1",{})
    assert c.check(forged).rejection_class=="CHECKER_FAILURE"
    assert IdentityChecker().synthetic is True
def test_02_rational_claim_and_algebraic_binding():
    c=RationalClaimChecker()
    claim={"kind":"rational_claim","statement":"x/2 + y == 3/4"}
    req=c.request("C1",claim,{"kind":"rational_claim","bindings":{"x":"1/2","y":"1/2"}})
    assert c.check(req).verdict=="PASS"  # exact rationals
    req=c.request("C1",claim,{"kind":"rational_claim","bindings":{"x":"1/2"}})
    assert c.check(req).rejection_class=="INVALID_WITNESS"  # missing binding
    req=c.request("C1",claim,{"kind":"rational_claim",
                              "bindings":{"x":"1/2","y":"1/2","z":"9"}})
    assert c.check(req).rejection_class=="INVALID_WITNESS"  # substituted binding
    req=c.request("C1",claim,{"kind":"rational_claim","statement":"1 == 1",
                              "bindings":{"x":"1/2","y":"1/2"}})
    assert c.check(req).rejection_class=="INVALID_WITNESS"  # unrelated statement
    a=AlgebraicChecker()
    claim={"kind":"algebraic","a":"0","b":"1","d":2,"coeffs":[-2,0,1]}
    assert a.check(a.request("A1",claim,{"kind":"algebraic","a":"0","b":"1"})).verdict=="PASS"
    r=a.check(a.request("A1",claim,{"kind":"algebraic","a":"1","b":"1"}))
    assert r.rejection_class=="INVALID_WITNESS"
def test_04_real_lean_contract():
    lean=os.path.expanduser(
        "~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean")
    if not Path(lean).is_file():
        pytest.skip("real Lean v4.35.0 NOT_RUN: binary absent")
    c=LeanChecker(lean_binary=lean)
    claim={"kind":"lean","declaration":"t","statement":"1 = 1"}
    r=c.check(c.request("L1",claim,{"kind":"lean","source":"theorem t : 1 = 1 := rfl\n"}))
    assert r.verdict=="PASS" and "Lean" in r.detail and "axioms=[]" in r.detail
    r=c.check(c.request("L1",claim,{"kind":"lean",
        "source":"theorem t : 1 = 1 := by sorry\n"}))
    assert r.verdict=="FAIL" and r.rejection_class=="INVALID_WITNESS"
    r=c.check(c.request("L1",{"kind":"lean","declaration":"t","statement":"1 = 2"},
        {"kind":"lean","source":"theorem t : 1 = 2 := by decide\n"}))
    assert r.verdict=="FAIL"  # kernel rejects; audit never reached as PASS
    r=c.check(c.request("L1",claim,{"kind":"lean","source":"import Mathlib\ntheorem t : 1 = 1 := rfl\n"}))
    assert r.rejection_class=="INVALID_WITNESS"  # unapproved import
def test_05_rejection_classes_distinct(tmp_path):
    assert classify_witness(None)[0]=="ASSERTION_ONLY"
    assert classify_witness(("rational","((("))[0]=="MALFORMED_WITNESS"
    assert classify_witness(("rational","1 == 2"))[0]=="INVALID_WITNESS"
    assert classify_witness(("crucible","/nope.py"))[0]=="CHECKER_FAILURE"
    cand=tmp_path/"cand.py"; cand.write_text("x=1\n")
    cls,eff=classify_witness(("crucible",str(cand)),
                             crucible_evaluator=lambda p:{"verdict":"FAIL"})
    assert (cls,eff)==("VALID_COUNTEREXAMPLE",True)
    cls,eff=classify_witness(("crucible",str(cand)),
                             crucible_evaluator=lambda p:1/0)
    assert (cls,eff)==("CHECKER_FAILURE",False)
    # only valid counterexample obstructs
    r=adjudicate(["1. Reject\nWITNESS: rational: 1 == 2","1. Keep"],"PASS")
    assert r["terminal"]=="VERIFIED" and r["rejection_classes"][0]=="INVALID_WITNESS"
def _roster():
    return parse_roster({"models":[
        {"id":"a","provider":"p1","cost_class":"free","family":"f1","cost_units":0},
        {"id":"a","provider":"p2","cost_class":"free","family":"f2","cost_units":0},
        {"id":"paid","provider":"p1","cost_class":"metered","family":"f3","cost_units":1},
        {"id":"gone","provider":"p1","cost_class":"free","family":"f4","cost_units":0,
         "availability":"unavailable"}],
        "presets":{}})
def test_07_09_budget_paid_availability_ambiguous():
    roster=_roster()
    with pytest.raises(Refusal) as e: roster.resolve("a")
    assert e.value.code=="AMBIGUOUS_MODEL"
    calls=[]
    rp=RoutingProvider(roster,lambda e,p:(calls.append(e.key),("ok",{}))[1])
    with pytest.raises(ProviderFailure) as e: rp.call("constructor","paid","p")
    assert e.value.kind=="paid_refused" and calls==[]  # pre-invocation
    with pytest.raises(ProviderFailure): rp.call("constructor","gone","p")
    assert calls==[]
    # host budget: failed attempts + fallbacks counted, never exceeds limit
    def inner(entry,prompt):
        calls.append(entry.key); raise ProviderFailure("provider_error","down")
    acc=BudgetAccountant(1,0)
    rp=RoutingProvider(roster,inner,accountant=acc)
    with pytest.raises(Refusal) as e: rp.call("opposer","p1:a","p")
    assert e.value.code=="BUDGET_INSUFFICIENT"
    assert len(calls)==1 and acc.spent_calls==1
    assert acc.snapshot()["cost_unit_kind"]=="accounting_units_not_currency"
def test_09_roster_validation_hardening():
    for bad in [
        {"models":[{"id":"a","provider":"p","cost_class":"cheap","family":"f"}]},
        {"models":[{"id":"a","provider":"p","cost_class":"free","family":"f",
                    "availability":"probably"}]},
        {"models":[{"id":"a","provider":"p","cost_class":"free","family":"f",
                    "short_seats_only":"yes"}]},
        {"models":[{"id":"a","provider":"p","cost_class":"free","family":"f",
                    "max_output_tokens":True}]},
        {"models":[]},
        {"models":[{"id":"a","provider":"p","cost_class":"free","family":"f"}],
         "presets":{"default":{"constructor":3}}},
    ]:
        with pytest.raises(Refusal): parse_roster(bad)
def test_12_state_hardening():
    base=lambda: load_state(EXAMPLES/"state.yaml").to_dict()
    cases=[]
    d=base(); d["dead_ends"][0]["id"]="OP1"; cases.append(d)          # cross-collection dup
    d=base(); d["sanctuary"]=[{"idea_id":"S1","entered_round":99,"text":"x"}]; cases.append(d)
    d=base(); d["mutagens"]=["teleport"]; cases.append(d)              # unknown mutagen
    d=base(); d["portfolio"]={}; cases.append(d)                       # missing slots
    d=base(); d["budget"]={"max_calls":10}; cases.append(d)            # missing field
    d=base(); d["operons"]=[{"id":"OP1"}]; cases.append(d)             # missing text
    d=base(); d["stage_antibodies"]={"opposer":["AB001","AB001"]}; cases.append(d)
    d=base(); d["budget"]["spent_calls"]=True; cases.append(d)         # bool-as-int
    d=base(); d["prompt"]="x"*200001; cases.append(d)                  # unbounded field
    for d in cases:
        with pytest.raises(Refusal): validate_state_dict(d)
    with pytest.raises(Refusal) as e: load_yaml_text("a: 1\na: 2\n")
    assert e.value.code=="DUPLICATE_KEY"
    with pytest.raises(Refusal): load_yaml_text("x: "+"y"*1000001)
def test_12_consolidator_transition_custody():
    from omega_engine.consolidator import validate_consolidation
    from omega_engine.errors import dump_yaml
    prev=load_state(EXAMPLES/"state.yaml")
    d=prev.to_dict(); d["round_id"]=6
    d["antibodies"][0]["definition"]="silently redefined definition text"
    with pytest.raises(Refusal) as e: validate_consolidation(prev,dump_yaml(d))
    assert e.value.code=="ANTIBODY_REDEFINED"
    d=prev.to_dict(); d["round_id"]=6; d["budget"]["max_calls"]=1
    with pytest.raises(Refusal) as e: validate_consolidation(prev,dump_yaml(d))
    assert e.value.code=="BUDGET_NOT_MONOTONE"
