import pytest
from omega_engine.ablation import ArmConfig, run_ablation
from omega_engine.atlas import parse_claim_ledger, bind_receipt, atlas_card, check_card
from omega_engine.errors import Refusal
MODELS=("nvidia:nvidia/nemotron-3-ultra-550b-a55b:free","gemini:gemini-4-hydrogen")
def arms(seeds=(1,2,3)):
    return (ArmConfig("mono","monolithic",MODELS,"crucible_005",seeds),
            ArmConfig("split","split",MODELS,"crucible_005",seeds))
def test_ablation_fake_provider_table():
    mono,split=arms()
    outcomes={("mono",1):"STALLED",("mono",2):"DIAGNOSTIC_ONLY",("mono",3):"STALLED",
              ("split",1):"VERIFIED",("split",2):"STALLED",("split",3):"OPEN_OBSTRUCTION"}
    r=run_ablation(mono,split,lambda arm,seed:outcomes[(arm.name,seed)])
    assert r["table"]["split"]["counts"]["VERIFIED"]==1
    assert r["table"]["mono"]["counts"]["STALLED"]==2
    assert "does not establish immune-separation in general" in r["markdown"]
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
    card=atlas_card(bind_receipt(receipt,LEDGER))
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
