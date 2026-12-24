import json
import pytest
from omega_engine.controller import run_loop, replay_receipts, call_with_retry
from omega_engine.engine import Seat, FakeProvider
from omega_engine.errors import Refusal, ProviderFailure
from omega_engine.gate import gate, FIXTURES
def runner_from(outcomes):
    it=iter(outcomes)
    return lambda rnd: next(it)
def out(verdict=None,new=0,portfolio=None,calls=1,cost=0,**kw):
    d={"new_checked_operons":new,"portfolio":portfolio,
       "calls_used":calls,"cost_units":cost}
    if verdict is not None: d["verifier_input"]=verdict
    d.update(kw); return d
def loop(runner,*a,**kw):
    # host-supplied checker: identity over the payload in these fixtures
    kw.setdefault("verify",lambda payload:payload)
    kw.setdefault("verifier_name","test_host_checker")
    return run_loop(runner,*a,**kw)
def test_gate_fixtures():
    for verdict,eff,budget,stalled,diag,terminal in FIXTURES:
        assert gate(verdict,eff,budget,stalled,diag)["terminal"]==terminal
def test_verified_only_on_host_pass():
    r=loop(runner_from([out("PASS",new=1)]),5,10,0)
    assert r["terminal"]=="VERIFIED"
    r=loop(runner_from([out("FAIL",effective_reject=True)]),5,10,0)
    assert r["terminal"]=="OPEN_OBSTRUCTION"
    r=loop(runner_from([out("INCONCLUSIVE",diagnostic=True)]),5,10,0)
    assert r["terminal"]=="DIAGNOSTIC_ONLY"
def test_stall_rule_k_rounds():
    r=loop(runner_from([out("FAIL",portfolio=["a",None,None])]*5),5,10,0,stall_k=3)
    assert r["terminal"]=="STALLED" and r["rounds"]==3
def test_budget_exhaustion_is_stalled_never_verified():
    r=loop(runner_from([out("FAIL",new=1,calls=2),out("PASS",new=1,calls=2)]),5,3,0)
    # second round exceeds call budget: PASS produced over budget does not verify
    assert r["terminal"]=="STALLED" and r["reason"]=="budget_exhausted"
def test_replay_reproduces_terminal(tmp_path):
    p=tmp_path/"receipts.jsonl"
    r=loop(runner_from([out("FAIL",new=1),out("PASS",new=1)]),5,10,0,receipts_path=p)
    assert replay_receipts(p)["terminal"]==r["terminal"]=="VERIFIED"
def test_tampered_receipt_refused(tmp_path):
    p=tmp_path/"receipts.jsonl"
    loop(runner_from([out("FAIL",portfolio=["a",None,None])]*3),5,10,0,stall_k=3,receipts_path=p)
    lines=p.read_text().splitlines()
    rec=json.loads(lines[1]); rec["new_checked_operons"]=99  # fabricate progress
    lines[1]=json.dumps(rec,sort_keys=True); p.write_text("\n".join(lines)+"\n")
    with pytest.raises(Refusal) as e: replay_receipts(p)
    assert e.value.code=="RECEIPT_TAMPERED"
def test_fabricated_pass_terminal_refused(tmp_path):
    p=tmp_path/"receipts.jsonl"
    loop(runner_from([out("FAIL",diagnostic=True)]),5,10,0,receipts_path=p)
    lines=[json.loads(l) for l in p.read_text().splitlines()]
    lines[1]["terminal"]="VERIFIED"
    # re-chain hashes so only the recomputation can catch it
    import hashlib
    prev="0"*64
    for rec in lines:
        rec["prev_hash"]=prev
        rec["record_hash"]=hashlib.sha256(json.dumps(
            {k:v for k,v in rec.items() if k!="record_hash"},sort_keys=True,separators=(",",":")).encode()).hexdigest()
        prev=rec["record_hash"]
    p.write_text("\n".join(json.dumps(r,sort_keys=True) for r in lines)+"\n")
    with pytest.raises(Refusal) as e: replay_receipts(p)
    assert e.value.code=="RECEIPT_TERMINAL_MISMATCH"
def test_retry_limit_3():
    seat=Seat("constructor","m")
    flaky=FakeProvider({"constructor":[ProviderFailure("empty_content","x"),
                                       ProviderFailure("provider_error","y"),"ok reply"]})
    reply,attempts=call_with_retry(flaky,seat,"p")
    assert reply.text=="ok reply" and attempts==3
    dead=FakeProvider({"constructor":[ProviderFailure("empty_content","x")]*5})
    with pytest.raises(ProviderFailure): call_with_retry(dead,seat,"p")
    assert len(dead.calls)==3

def test_fabricated_runner_verdict_refused():
    # no verifier_input, no host verifier: a bare PASS assertion cannot verify
    with pytest.raises(Refusal) as e:
        run_loop(runner_from([{"harness_verdict":"PASS","calls_used":1}]),5,10,0)
    assert e.value.code=="VERDICT_UNAUTHENTICATED"
    # payload without host wiring also refuses
    with pytest.raises(Refusal) as e:
        run_loop(runner_from([out("PASS",new=1)]),5,10,0)
    assert e.value.code=="VERDICT_UNAUTHENTICATED"
    # runner claim disagreeing with host result refuses
    with pytest.raises(Refusal) as e:
        loop(runner_from([out("FAIL",new=1,harness_verdict="PASS")]),5,10,0)
    assert e.value.code=="VERDICT_MISMATCH"
    # effective reject without host FAIL refuses
    with pytest.raises(Refusal) as e:
        loop(runner_from([out("PASS",new=1,effective_reject=True)]),5,10,0)
    assert e.value.code=="EFFECTIVE_REJECT_UNAUTHENTICATED"
def test_replay_verified_without_host_round_refused(tmp_path):
    # re-chained receipt claiming VERIFIED from a runner-asserted PASS
    p=tmp_path/"receipts.jsonl"
    loop(runner_from([out("PASS",new=1)]),5,10,0,receipts_path=p)
    lines=[json.loads(l) for l in p.read_text().splitlines()]
    lines[1]["verdict_source"]="none"
    import hashlib
    prev="0"*64
    for rec in lines:
        rec["prev_hash"]=prev
        rec["record_hash"]=hashlib.sha256(json.dumps(
            {k:v for k,v in rec.items() if k!="record_hash"},sort_keys=True,separators=(",",":")).encode()).hexdigest()
        prev=rec["record_hash"]
    p.write_text("\n".join(json.dumps(r,sort_keys=True) for r in lines)+"\n")
    with pytest.raises(Refusal) as e: replay_receipts(p)
    assert e.value.code=="RECEIPT_UNAUTHENTICATED"
