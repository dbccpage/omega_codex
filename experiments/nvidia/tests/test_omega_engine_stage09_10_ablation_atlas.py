import pytest
from dataclasses import replace
from omega_engine.ablation import ArmConfig, ablation_run_binding, run_ablation
from omega_engine.atlas import (parse_claim_ledger, bind_receipt, atlas_card,
                                check_card, ledger_revision)
from omega_engine.controller import BudgetAccountant, run_loop
from omega_engine.errors import Refusal
from omega_engine.verifiers import RationalIdentityChecker
MODELS=("nvidia:nvidia/nemotron-3-ultra-550b-a55b:free","gemini:gemini-4-hydrogen")
TRUE="(x+1)**2 == x**2 + 2*x + 1"; FALSE="(x+1)**2 == x**2 + 1"
CHECKER=RationalIdentityChecker()
def arms(seeds=(1,2,3)):
    kw=dict(budget_calls=10,prompt_config={"template":"synthetic_v1"},
            crucible_version="v1",checker_name=CHECKER.name,
            checker_version=CHECKER.version,experiment_id="exp-1",
            problem={"claim_id":"C1","statement":TRUE},
            initial_state={"round_id":1},checker_config=CHECKER.config,
            model_config={"models":list(MODELS)},
            prompt_template="synthetic_v1",execution_origin="SYNTHETIC")
    return (ArmConfig("mono","monolithic",MODELS,"crucible_005",seeds,**kw),
            ArmConfig("split","split",MODELS,"crucible_005",seeds,**kw))
def receipt_for(tmp_path, arm, seed, stmt, run_id=None, **kw):
    p=tmp_path/f"{arm.name}-{seed}-{run_id or seed}.jsonl"
    acc=BudgetAccountant(10,0); acc.reserve(1)
    out={"verification":{"claim_id":"C1",
            "claim":{"kind":"rational_identity","statement":stmt},
            "witness":{"kind":"rational_identity","statement":stmt}},
         "new_checked_operons":1}
    out.update(kw)
    run_loop(lambda rnd: out,5,10,0,receipts_path=p,checker=CHECKER,accountant=acc,
             run_binding=ablation_run_binding(arm,seed,run_id or f"{arm.name}-{seed}"))
    return p
def test_ablation_fake_provider_table(tmp_path):
    mono,split=arms()
    outcomes={("mono",1):(FALSE,{"diagnostic":True}),("mono",2):(FALSE,{"diagnostic":True}),
              ("mono",3):(FALSE,{"diagnostic":True}),
              ("split",1):(TRUE,{}),("split",2):(FALSE,{"diagnostic":True}),
              ("split",3):(FALSE,{"effective_reject":True})}
    arm_by_name={"mono":mono,"split":split}
    def runner(arm,seed):
        stmt,kw=outcomes[(arm.name,seed)]
        return receipt_for(tmp_path,arm,seed,stmt,**kw)
    r=run_ablation(mono,split,runner,checker=CHECKER)
    assert r["table"]["split"]["counts"]["VERIFIED"]==1
    assert r["table"]["split"]["counts"]["OPEN_OBSTRUCTION"]==1
    assert r["table"]["mono"]["counts"]["DIAGNOSTIC_ONLY"]==3
    assert "does not establish immune-separation in general" in r["markdown"]
def test_ablation_receipt_reuse_and_duplicate_run_refused(tmp_path):
    mono,split=arms()
    p=receipt_for(tmp_path,mono,1,TRUE)
    with pytest.raises(Refusal) as e:
        run_ablation(mono,split,lambda a,s:p,checker=CHECKER)
    assert e.value.code in ("ABLATION_RECEIPT_REUSE","ABLATION_BINDING_MISMATCH")
    # distinct receipts but same run_id
    def runner(arm,seed):
        return receipt_for(tmp_path,arm,seed,TRUE,run_id="same-run")
    with pytest.raises(Refusal) as e:
        run_ablation(mono,split,runner,checker=CHECKER)
    assert e.value.code=="ABLATION_DUPLICATE_RUN_ID"
def test_ablation_unverified_and_incomplete_reported(tmp_path):
    mono,split=arms()
    def runner(arm,seed):
        if seed==3: return {"incomplete":"runner crashed (synthetic)"}
        return receipt_for(tmp_path,arm,seed,TRUE)
    # no checker: VERIFIED receipts are transition-only, not counted verified
    r=run_ablation(mono,split,runner)
    for arm in ("mono","split"):
        assert r["table"][arm]["counts"]["VERIFIED"]==0
        assert r["table"][arm]["unverified_counts"]["VERIFIED"]==2
        assert len(r["table"][arm]["incomplete"])>=1
def test_ablation_fabricated_terminal_refused(tmp_path):
    mono,split=arms()
    with pytest.raises(Refusal) as e: run_ablation(mono,split,lambda a,s:"VERIFIED",checker=CHECKER)
    assert e.value.code=="ABLATION_TERMINAL_UNAUTHENTICATED"
    def runner(arm,seed):
        return {"receipts_path":receipt_for(tmp_path,arm,seed,FALSE,diagnostic=True),
                "terminal":"VERIFIED"}
    with pytest.raises(Refusal) as e:
        run_ablation(mono,split,runner,checker=CHECKER)
    assert e.value.code=="ABLATION_TERMINAL_MISMATCH"
def test_ablation_duplicate_arm_name_refused():
    mono,split=arms(); split=replace(split,name="mono")
    with pytest.raises(Refusal) as e: run_ablation(mono,split,lambda a,s:"STALLED")
    assert e.value.code=="ABLATION_ARMS"
def test_ablation_refusals():
    mono,split=arms(seeds=(1,2))
    with pytest.raises(Refusal) as e: run_ablation(mono,split,lambda a,s:"STALLED")
    assert e.value.code=="ABLATION_SEEDS"
    mono,split=arms(); split=replace(split,models=("other/model",))
    with pytest.raises(Refusal) as e: run_ablation(mono,split,lambda a,s:"STALLED")
    assert e.value.code=="ABLATION_MODELS"
    mono,split=arms(); split=replace(split,seeds=(1,2,4))  # unpaired seeds
    with pytest.raises(Refusal) as e: run_ablation(mono,split,lambda a,s:"STALLED")
    assert e.value.code=="ABLATION_SEEDS"
    mono,split=arms(); split=replace(split,budget_calls=11)  # unequal budgets
    with pytest.raises(Refusal) as e: run_ablation(mono,split,lambda a,s:"STALLED")
    assert e.value.code=="ABLATION_BUDGET"
LEDGER="""# Ledger
| Claim ID | Statement | Status |
| --- | --- | --- |
| `ONE-SAY-01` | x | `HOST_CHECKED` |
| `ONE-ENC-02` | y | `OPEN` |
"""
def test_atlas_bind_and_card_check():
    rows=parse_claim_ledger(LEDGER)
    assert set(rows)=={"ONE-SAY-01","ONE-ENC-02"}
    assert rows["ONE-ENC-02"]["status"]=="OPEN"
    receipt={"round_id":5,"terminal":"DIAGNOSTIC_ONLY","claim_ids":["ONE-SAY-01"]}
    binding=bind_receipt(receipt,LEDGER)
    assert binding["terminal_source"]=="receipt_asserted_unverified"
    assert binding["hash_role"]=="index_only_not_provenance"
    assert binding["ledger_revision"]==ledger_revision(LEDGER)
    assert binding["claim_bindings"][0]["verified_binding"] is False
    assert binding["claim_bindings"][0]["status_promoted"] is False
    card=atlas_card(binding)
    assert "terminal (receipt-asserted, unverified): DIAGNOSTIC_ONLY" in card
    assert check_card(card,LEDGER,receipt)["terminal"]=="DIAGNOSTIC_ONLY"
    assert "AuthorityEffect: None" in card
    with pytest.raises(Refusal) as e:
        bind_receipt(receipt,LEDGER,expected_ledger_revision="0"*64)
    assert e.value.code=="LEDGER_REVISION_MISMATCH"
def test_atlas_unrelated_witness_no_verified_binding():
    receipt={"round_id":5,"terminal":"VERIFIED","claim_bindings":[
        {"claim_id":"ONE-SAY-01",
         "claim":{"kind":"rational_identity","statement":TRUE},
         "witness":{"kind":"rational_identity","statement":"1 == 1"},
         "verification_level":"CHECKER_REEXECUTED"}]}
    b=bind_receipt(receipt,LEDGER)
    assert b["claim_bindings"][0]["verified_binding"] is False
    assert b["terminal_source"]=="receipt_asserted_unverified"
    assert b["claim_bindings"][0]["ledger_status"]=="HOST_CHECKED"
def test_atlas_unknown_claim_and_tamper_refused():
    receipt={"round_id":5,"terminal":"VERIFIED","claim_ids":["NOPE-99"]}
    with pytest.raises(Refusal) as e: bind_receipt(receipt,LEDGER)
    assert e.value.code=="UNKNOWN_CLAIM_ID"
    receipt={"round_id":5,"terminal":"STALLED","claim_ids":[]}
    card=atlas_card(bind_receipt(receipt,LEDGER)).replace("STALLED","VERIFIED")
    with pytest.raises(Refusal) as e: check_card(card,LEDGER,receipt)
    assert e.value.code=="CARD_TAMPERED"
    card=atlas_card(bind_receipt(receipt,LEDGER)).replace(
        "terminal (receipt-asserted, unverified)","terminal")
    with pytest.raises(Refusal) as e: check_card(card,LEDGER,receipt)
    assert e.value.code=="CARD_FIELD_MISSING"
