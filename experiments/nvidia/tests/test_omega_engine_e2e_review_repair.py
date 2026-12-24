"""End-to-end offline: deterministic all-stages pipeline + fabrication
refusals. No live model calls; synthetic plumbing only."""
import json
from pathlib import Path
import pytest
from omega_engine.ablation import ArmConfig, run_ablation
from omega_engine.controller import BudgetAccountant, run_loop
from omega_engine.engine import run_offline_pipeline
from omega_engine.errors import Refusal
from omega_engine.verifiers import RationalIdentityChecker
def test_offline_pipeline_all_stages(tmp_path):
    receipt=run_offline_pipeline(tmp_path/"offline")
    assert receipt["synthetic"] is True
    assert receipt["terminal"]=="VERIFIED"
    assert receipt["replay_level"]=="CHECKER_REEXECUTED"
    for stage in ("state_load","stage_graph_order_enforced","ingestion_synthetic_proposal",
                  "opposition_valid_counterexample_classification",
                  "consolidator_validation",
                  "independent_checking_controller_host_budget_receipt",
                  "independent_replay_checker_reexecution",
                  "ablation_paired_bound_receipts","atlas_binding"):
        assert stage in receipt["stages_executed"], stage
    assert any("live_model_calls: NOT_RUN" in s for s in receipt["stages_skipped"])
    assert receipt["ablation"]["split"]["counts"]["VERIFIED"]==3
    assert receipt["ablation"]["mono"]["counts"]["DIAGNOSTIC_ONLY"]==3
    assert receipt["atlas"]["claim_bindings"][0]["verified_binding"] is True
    assert receipt["atlas"]["claim_bindings"][0]["status_promoted"] is False
    saved=json.loads((tmp_path/"offline"/"offline_receipt.json").read_text())
    assert saved["terminal"]=="VERIFIED"
    # deterministic: second run identical receipt
    again=run_offline_pipeline(tmp_path/"offline2")
    assert again==receipt
def test_e2e_fabrication_refusals(tmp_path):
    with pytest.raises(Refusal) as e:
        run_loop(lambda rnd:{"harness_verdict":"PASS","calls_used":1},5,10,0)
    assert e.value.code=="VERDICT_UNAUTHENTICATED"
    kw=dict(prompt_config={"template":"synthetic_v1"},experiment_id="exp-e2e",
            problem={"claim_id":"C1"},initial_state={"round_id":1},
            prompt_template="synthetic_v1")
    mono=ArmConfig("mono","monolithic",("m",),"c",(1,2,3),**kw)
    split=ArmConfig("split","split",("m",),"c",(1,2,3),**kw)
    with pytest.raises(Refusal) as e:
        run_ablation(mono,split,lambda arm,seed:"VERIFIED")
    assert e.value.code=="ABLATION_TERMINAL_UNAUTHENTICATED"
    # false claim through the real host checker does not verify
    checker=RationalIdentityChecker(); acc=BudgetAccountant(10,0)
    stmt="(x+1)**2 == x**2 + 1"
    def run(rnd):
        acc.reserve(1)
        return {"verification":{"claim_id":"C1",
                "claim":{"kind":"rational_identity","statement":stmt},
                "witness":{"kind":"rational_identity","statement":stmt}},
                "diagnostic":True}
    result=run_loop(run,5,10,0,checker=checker,accountant=acc)
    assert result["terminal"]=="DIAGNOSTIC_ONLY"
