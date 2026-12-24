import pytest
from omega_engine.ablation import ArmConfig, run_ablation
from omega_engine.atlas import parse_claim_ledger, bind_receipt, atlas_card, check_card
from omega_engine.controller import run_loop
from omega_engine.errors import Refusal
MODELS=("nvidia:nvidia/nemotron-3-ultra-550b-a55b:free","gemini:gemini-4-hydrogen")
def arms(seeds=(1,2,3)):
    return (ArmConfig("mono","monolithic",MODELS,"crucible_005",seeds),
            ArmConfig("split","split",MODELS,"crucible_005",seeds))
def receipt_for(tmp_path, name, verdict, **kw):
    """Real controller receipt whose terminal ablation must replay, not trust."""
    p=tmp_path/f"{name}.jsonl"
    out={"verifier_input":verdict,"new_checked_operons":1,"calls_used":1}; out.update(kw)
    run_loop(lambda rnd: out,5,10,0,receipts_path=p,
             verify=lambda payload:payload,verifier_name="test_host_checker")
    return p
def test_ablation_fake_provider_table(tmp_path):
    mono,split=arms()
    outcomes={("mono",1):("FAIL",{"diagnostic":True}),("mono",2):("INCONCLUSIVE",{"diagnostic":True}),
              ("mono",3):("FAIL",{"diagnostic":True}),
              ("split",1):("PASS",{}),("split",2):("FAIL",{"diagnostic":True}),
              ("split",3):("FAIL",{"effective_reject":True})}
    def runner(arm,seed):
        verdict,kw=outcomes[(arm.name,seed)]
        return receipt_for(tmp_path,f"{arm.name}-{seed}",verdict,**kw)
    r=run_ablation(mono,split,runner)
    assert r["table"]["split"]["counts"]["VERIFIED"]==1
    assert r["table"]["split"]["counts"]["OPEN_OBSTRUCTION"]==1
    assert r["table"]["mono"]["counts"]["DIAGNOSTIC_ONLY"]==3
    assert "does not establish immune-separation in general" in r["markdown"]
def test_ablation_fabricated_terminal_refused(tmp_path):
    mono,split=arms()
    with pytest.raises(Refusal) as e: run_ablation(mono,split,lambda a,s:"VERIFIED")
    assert e.value.code=="ABLATION_TERMINAL_UNAUTHENTICATED"
    p=receipt_for(tmp_path,"diag","INCONCLUSIVE",diagnostic=True)
    with pytest.raises(Refusal) as e:
        run_ablation(mono,split,lambda a,s:{"receipts_path":p,"terminal":"VERIFIED"})
    assert e.value.code=="ABLATION_TERMINAL_MISMATCH"
def test_ablation_duplicate_arm_name_refused():
    mono,split=arms(); split.name="mono"
    with pytest.raises(Refusal) as e: run_ablation(mono,split,lambda a,s:"STALLED")
    assert e.value.code=="ABLATION_ARMS"
def test_ablation_refusals():
    mono,split=arms(seeds=(1,2))
    with pytest.raises(Refusal) as e: run_ablation(mono,split,lambda a,s:"STALLED")
    assert e.value.code=="ABLATION_SEEDS"
    mono,split=arms(); split.models=("other/model",)
    with pytest.raises(Refusal) as e: run_ablation(mono,split,lambda a,s:"STALLED")
    assert e.value.code=="ABLATION_MODELS"
LEDGER="""# Ledger
| Claim ID | Statement | Status |
| --- | --- | --- |
| `ONE-SAY-01` | x | `HOST_CHECKED` |
| `ONE-ENC-02` | y | `HOST_CHECKED` |
"""
def test_atlas_bind_and_card_check():
    assert parse_claim_ledger(LEDGER)=={"ONE-SAY-01","ONE-ENC-02"}
    receipt={"round_id":5,"terminal":"DIAGNOSTIC_ONLY","claim_ids":["ONE-SAY-01"]}
    binding=bind_receipt(receipt,LEDGER)
    assert binding["terminal_source"]=="receipt_asserted_unverified"
    assert binding["hash_role"]=="index_only_not_provenance"
    card=atlas_card(binding)
    assert "terminal (receipt-asserted, unverified): DIAGNOSTIC_ONLY" in card
    assert "receipt_sha256 (index only, not provenance):" in card
    assert check_card(card,LEDGER,receipt)["terminal"]=="DIAGNOSTIC_ONLY"
    assert "AuthorityEffect: None" in card
def test_atlas_unknown_claim_and_tamper_refused():
    receipt={"round_id":5,"terminal":"VERIFIED","claim_ids":["NOPE-99"]}
    with pytest.raises(Refusal) as e: bind_receipt(receipt,LEDGER)
    assert e.value.code=="UNKNOWN_CLAIM_ID"
    receipt={"round_id":5,"terminal":"STALLED","claim_ids":[]}
    card=atlas_card(bind_receipt(receipt,LEDGER)).replace("STALLED","VERIFIED")
    with pytest.raises(Refusal) as e: check_card(card,LEDGER,receipt)
    assert e.value.code=="CARD_TAMPERED"
    # stripping the unverified label is tampering too
    card=atlas_card(bind_receipt(receipt,LEDGER)).replace(
        "terminal (receipt-asserted, unverified)","terminal")
    with pytest.raises(Refusal) as e: check_card(card,LEDGER,receipt)
    assert e.value.code=="CARD_FIELD_MISSING"
