"""End-to-end (fake provider only): state load -> round -> host-verifier
controller loop -> receipt replay -> ablation over receipts -> atlas binding,
plus the fabricated-verdict/terminal refusal paths. No live model calls;
does not establish any research result."""
import json
from pathlib import Path
import pytest
from omega_engine.ablation import ArmConfig, run_ablation
from omega_engine.atlas import bind_receipt, atlas_card, check_card
from omega_engine.controller import run_loop, replay_receipts
from omega_engine.engine import Seat, FakeProvider, run_round
from omega_engine.errors import Refusal
from omega_engine.state import load_state
from omega_engine.verifiers import RationalIdentityVerifier
HERE=Path(__file__).resolve().parent.parent
LEDGER="| Claim ID | S |\n|---|---|\n| `ONE-SAY-01` | y |\n"
CRUCIBLE='''import json,sys
cmd=sys.argv[1]
if cmd=="extract": print(json.dumps({"status":"PASS","written":[],"problems":[]}))
elif cmd=="run": print(json.dumps({"verdict":"PASS","checks":[]}))
elif cmd=="check-yaml": print(json.dumps({"status":"PASS"}))
'''
def test_e2e_fake_round_to_atlas(tmp_path):
    state=load_state(HERE/"omega_engine/examples/state.yaml")
    crucible=tmp_path/"crucible_stub.py"; crucible.write_text(CRUCIBLE)
    seats={n:Seat(n,"fake-model") for n in ("constructor","opposer","consolidator")}
    provider=FakeProvider({
        "constructor":["candidate text"],
        "opposer":["no effective counter-witness"],
        "consolidator":["```yaml\nround_id: 6\nprompt: p\noperons: []\ndead_ends: []\n"
                        "antibodies: []\nportfolio: {}\nbudget: {}\n```"]})
    receipt=run_round(tmp_path/"round",seats,provider,str(crucible),state=state)
    assert receipt["terminal"]=="ROUND_COMPLETE"
    # controller: runner supplies only the claim payload; host verifier decides
    verifier=RationalIdentityVerifier()
    receipts=tmp_path/"receipts.jsonl"
    def runner(rnd):
        return {"verifier_input":"(x+1)**2 == x**2 + 2*x + 1",
                "new_checked_operons":1,"calls_used":3,"claim_ids":["ONE-SAY-01"]}
    result=run_loop(runner,5,10,0,receipts_path=receipts,
                    verify=verifier.verify,verifier_name=verifier.name)
    assert result["terminal"]=="VERIFIED"
    assert replay_receipts(receipts)["terminal"]=="VERIFIED"
    # ablation counts only replayed terminals from receipts
    mono=ArmConfig("mono","monolithic",("fake-model",),"crucible_stub",(1,2,3))
    split=ArmConfig("split","split",("fake-model",),"crucible_stub",(1,2,3))
    table=run_ablation(mono,split,lambda arm,seed:receipts)
    assert table["table"]["mono"]["counts"]["VERIFIED"]==3
    assert table["table"]["split"]["counts"]["VERIFIED"]==3
    # atlas binding labels terminal unverified, hash index-only
    bound={"round_id":state.round_id,"terminal":result["terminal"],
           "claim_ids":["ONE-SAY-01"]}
    card=atlas_card(bind_receipt(bound,LEDGER))
    assert check_card(card,LEDGER,bound)["terminal_source"]=="receipt_asserted_unverified"
def test_e2e_fabrication_refusals(tmp_path):
    with pytest.raises(Refusal) as e:
        run_loop(lambda rnd:{"harness_verdict":"PASS","calls_used":1},5,10,0)
    assert e.value.code=="VERDICT_UNAUTHENTICATED"
    mono=ArmConfig("mono","monolithic",("fake-model",),"c",(1,2,3))
    split=ArmConfig("split","split",("fake-model",),"c",(1,2,3))
    with pytest.raises(Refusal) as e:
        run_ablation(mono,split,lambda arm,seed:"VERIFIED")
    assert e.value.code=="ABLATION_TERMINAL_UNAUTHENTICATED"
    # false claim through the real host verifier does not verify
    verifier=RationalIdentityVerifier()
    result=run_loop(lambda rnd:{"verifier_input":"(x+1)**2 == x**2 + 1",
                                "calls_used":1,"diagnostic":True},
                    5,10,0,verify=verifier.verify,verifier_name=verifier.name)
    assert result["terminal"]=="DIAGNOSTIC_ONLY"
