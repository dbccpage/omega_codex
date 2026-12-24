"""R01-R12 acceptance regressions. Synthetic/host only; no live calls."""
import os
from dataclasses import replace
from pathlib import Path
import pytest
from omega_engine.ablation import ArmConfig, ablation_run_binding, run_ablation
from omega_engine.atlas import bind_receipt
from omega_engine.consolidator import validate_consolidation
from omega_engine.controller import BudgetAccountant, replay_receipts, run_loop
from omega_engine.engine import ControlledProvider, FakeProvider, Seat, run_offline_pipeline
from omega_engine.errors import Refusal, dump_yaml
from omega_engine.opposition import classify_witness
from omega_engine.stage_graph import execute_stage_graph, parse_stage_graph
from omega_engine.state import load_state, state_identity, dump_state, load_state_text
from omega_engine.verifiers import (IdentityChecker, LeanChecker,
    RationalClaimChecker, RationalIdentityChecker)
EXAMPLES=Path(__file__).resolve().parents[1]/"omega_engine/examples"
TRUE="(x+1)**2 == x**2 + 2*x + 1"; FALSE="(x+1)**2 == x**2 + 1"
LEAN=os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean")

def ident(stmt):
    c=RationalIdentityChecker()
    return c.check(c.request("C",{"kind":"rational_identity","statement":stmt},
                             {"kind":"rational_identity","statement":stmt}))
def test_r01_undefined_rational_no_unrestricted_identity():
    for stmt in ("x/x == 1","(x*x)/x == x","1/(1/x) == x"):
        r=ident(stmt)
        assert r.verdict=="INCONCLUSIVE" and r.outcome=="UNSUPPORTED"
        assert r.mathematical_status=="NOT_ESTABLISHED"
    c=RationalClaimChecker()
    r=c.check(c.request("C",{"kind":"rational_claim","statement":"x/x == 1"},
                        {"kind":"rational_claim","bindings":{"x":0}}))
    assert r.verdict=="INCONCLUSIVE" and r.outcome=="UNSUPPORTED"
def test_r02_polynomial_identity_and_semantics():
    r=ident(TRUE)
    assert (r.verdict,r.outcome,r.mathematical_status)==("PASS","IDENTITY_PROVED","PROVED")
    assert r.execution_origin=="HOST" and r.research_status=="NOT_ESTABLISHED"
    assert RationalIdentityChecker().config["semantics"]["definedness"]=="total on Q^n"
def test_r03_false_identity_typed_refutation_not_assignment():
    r=ident(FALSE)
    assert r.verdict=="FAIL" and r.outcome=="IDENTITY_REFUTED"
    assert r.rejection_class is None and "no assignment" in r.detail
def test_r04_counterexample_domain_and_instance_scope():
    c=RationalClaimChecker()
    r=c.check(c.request("C",{"kind":"rational_claim","statement":"x*x == x"},
                        {"kind":"rational_claim","bindings":{"x":2}}))
    assert r.outcome=="COUNTEREXAMPLE_CHECKED"
    r=c.check(c.request("C",{"kind":"rational_claim","statement":"x*x == x"},
                        {"kind":"rational_claim","bindings":{"x":1}}))
    assert r.outcome=="INSTANCE_CHECKED"  # one instance, not universal
    r=c.check(c.request("C",{"kind":"rational_claim","statement":"x*x == x",
                             "scope":"universal"},
                        {"kind":"rational_claim","bindings":{"x":1}}))
    assert r.verdict=="INCONCLUSIVE" and r.outcome=="UNSUPPORTED"
@pytest.mark.skipif(not Path(LEAN).is_file(),reason="Lean NOT_RUN")
def test_r05_lean_different_elaborated_type_refused():
    c=LeanChecker(lean_binary=LEAN)
    claim={"kind":"lean","declaration":"foo","statement":"P"}
    r=c.check(c.request("L",claim,{"kind":"lean",
        "source":"def P : Prop := True\ntheorem foo : P := trivial\n"}))
    assert r.verdict=="FAIL"  # def pollution cannot redefine expected type
    claim={"kind":"lean","declaration":"foo","statement":"1 = 1"}
    r=c.check(c.request("L",claim,{"kind":"lean",
        "source":"theorem foo : 1 = 1 := rfl\n"}))
    assert r.verdict=="PASS" and "elaborated_type" in r.detail
    r=c.check(c.request("L",claim,{"kind":"lean",
        "source":"theorem foo : True := trivial\n"}))
    assert r.verdict=="FAIL"
@pytest.mark.skipif(not Path(LEAN).is_file(),reason="Lean NOT_RUN")
def test_r06_toolchain_mismatch_detected():
    c=LeanChecker(lean_binary=LEAN,expected_toolchain="4.33.0")
    r=c.check(c.request("L",{"kind":"lean","declaration":"foo","statement":"1 = 1"},
                        {"kind":"lean","source":"theorem foo : 1 = 1 := rfl\n"}))
    assert r.verdict=="INCONCLUSIVE" and "toolchain mismatch" in r.detail
    # repo pin is 4.35.0 (root lean-toolchain), matching the binary
    assert LeanChecker(lean_binary=LEAN).expected_toolchain=="4.35.0"
def test_r07_synthetic_not_live():
    c=IdentityChecker()
    r=c.check(c.request("C",{"kind":"x"},{"asserted_verdict":"PASS"}))
    assert r.execution_origin=="SYNTHETIC"
    assert r.mathematical_status=="NOT_ESTABLISHED"
    assert r.research_status=="NOT_ESTABLISHED" and r.authority_effect is None
    acc=BudgetAccountant(10,0); acc.reserve(1)
    out=run_loop(lambda rnd:{"verification":{"claim_id":"C",
        "claim":{"kind":"rational_identity","statement":TRUE},
        "witness":{"kind":"rational_identity","statement":TRUE}}},
        3,10,0,checker=RationalIdentityChecker(),accountant=acc,
        execution_origin="SYNTHETIC")
    assert out["terminal"]=="VERIFIED"  # terminal only...
    assert out["execution_origin"]=="SYNTHETIC"
    assert out["research_status"]=="NOT_ESTABLISHED"  # ...never live research
    assert out["replay_level"]=="NOT_REPLAYED"
def _arms(**over):
    checker=RationalIdentityChecker()
    kw=dict(budget_calls=10,prompt_config={"template":"t"},experiment_id="e1",
            problem={"claim_id":"C1","statement":TRUE},
            initial_state={"round_id":1},checker_config=checker.config,
            checker_name=checker.name,checker_version=checker.version,
            prompt_template="t",execution_origin="SYNTHETIC")
    kw.update(over)
    return (ArmConfig("mono","monolithic",("m",),"c",(1,2,3),**kw),
            ArmConfig("split","split",("m",),"c",(1,2,3),**kw)),checker
def test_r08_different_initial_problems_refused():
    (mono,split),checker=_arms()
    split=replace(split,problem={"claim_id":"C2","statement":FALSE})
    with pytest.raises(Refusal) as e:
        run_ablation(mono,split,lambda a,s:"x",checker=checker)
    assert e.value.code=="ABLATION_PROBLEM"
    (mono,split),checker=_arms()
    split=replace(split,initial_state={"round_id":2})
    with pytest.raises(Refusal) as e:
        run_ablation(mono,split,lambda a,s:"x",checker=checker)
    assert e.value.code=="ABLATION_PROBLEM"
def test_r09_checker_config_mismatch_invalidates_replay(tmp_path):
    (mono,split),checker=_arms()
    def runner(arm,seed):
        p=tmp_path/f"{arm.name}-{seed}.jsonl"
        acc=BudgetAccountant(10,0); acc.reserve(1)
        # executed with a different checker config than declared manifest
        other=LeanChecker(lean_binary="/nonexistent/lean")
        run_loop(lambda rnd:{"verification":{"claim_id":"C1",
            "claim":{"kind":"rational_identity","statement":TRUE},
            "witness":{"kind":"rational_identity","statement":TRUE}}},
            3,10,0,receipts_path=p,checker=checker,accountant=acc,
            run_binding=ablation_run_binding(
                replace(arm,checker_config=other.config),seed,f"{arm.name}-{seed}"))
        return p
    with pytest.raises(Refusal) as e:
        run_ablation(mono,split,runner,checker=checker)
    assert e.value.code=="ABLATION_BINDING_MISMATCH"
    # replay with mismatched checker config is UNVERIFIED, not reexecuted
    p=tmp_path/"one.jsonl"; acc=BudgetAccountant(10,0); acc.reserve(1)
    run_loop(lambda rnd:{"verification":{"claim_id":"C1",
        "claim":{"kind":"rational_identity","statement":TRUE},
        "witness":{"kind":"rational_identity","statement":TRUE}}},
        3,10,0,receipts_path=p,checker=checker,accountant=acc)
    rep=replay_receipts(p,checker=LeanChecker(lean_binary="/nonexistent/lean"))
    assert rep["verification_level"]=="UNVERIFIED"
    assert rep["replay_level"]=="UNVERIFIED"
def test_r10_verified_records_survive_serialization_consolidation():
    prev=load_state(EXAMPLES/"state.yaml")
    assert state_identity(prev)==state_identity(load_state_text(dump_state(prev)))
    d=prev.to_dict(); d["operons"]=list(reversed(d["operons"]))
    assert state_identity(d)==state_identity(prev)  # order is not identity
    nxt=prev.to_dict(); nxt["round_id"]=prev.round_id+1
    nxt["operons"]=[]; nxt["portfolio"]={k:None for k in nxt["portfolio"]}
    with pytest.raises(Refusal) as e:
        validate_consolidation(prev,dump_yaml(nxt))
    assert e.value.code=="VERIFIED_RECORD_DISCARDED"
def test_r11_failed_verification_no_atlas_promotion():
    ledger=("# L\n| Claim ID | Statement | Status |\n|---|---|---|\n"
            "| `C1` | s | `OPEN` |\n")
    receipt={"round_id":1,"terminal":"VERIFIED","claim_bindings":[
        {"claim_id":"C1","claim":{"kind":"rational_identity","statement":TRUE},
         "witness":{"kind":"rational_identity","statement":TRUE},
         "outcome":"IDENTITY_REFUTED","verdict":"FAIL",
         "verification_level":"CHECKER_REEXECUTED"}]}
    b=bind_receipt(receipt,ledger)
    assert b["claim_bindings"][0]["verified_binding"] is False
    assert b["claim_bindings"][0]["status_promoted"] is False
    assert b["terminal_source"]=="receipt_asserted_unverified"
def test_r12_offline_integration_live_path_interfaces(tmp_path):
    receipt=run_offline_pipeline(tmp_path/"off")
    assert receipt["execution_origin"]=="SYNTHETIC"
    assert receipt["research_status"]=="NOT_ESTABLISHED"
    # controlled adapter: same validation fake and live-shaped providers
    fake=ControlledProvider(FakeProvider(default="ok"))
    assert fake.execution_origin=="SYNTHETIC"
    assert fake.call(Seat("constructor","m"),"prompt").text=="ok"
    class LiveShaped:
        def call(self,seat,prompt):
            from omega_engine.engine import Reply
            return Reply("ok",{},"stop",seat.model_id)
    live=ControlledProvider(LiveShaped())
    assert live.execution_origin=="LIVE"
    assert live.call(Seat("constructor","m"),"prompt").text=="ok"
    with pytest.raises(Refusal):
        fake.call(Seat("constructor","m"),"")
    # opposition: CLAIM_ID assertion alone cannot obstruct
    cls,eff=classify_witness(("rational","CLAIM_ID: C1; 1 == 1"),
                             intended_claim_id="C1")
    assert eff is False
    # stage order enforced in execution
    stages=parse_stage_graph({"stages":[
        {"id":"b","executor":"host","handler":"h","requires":["a"]},
        {"id":"a","executor":"host","handler":"h","requires":[]}]})
    order=[]
    assert execute_stage_graph(stages,{"a":lambda s:order.append("a"),
                                       "b":lambda s:order.append("b")})==["a","b"]
    with pytest.raises(Refusal):
        execute_stage_graph(stages,{"a":lambda s:None})
