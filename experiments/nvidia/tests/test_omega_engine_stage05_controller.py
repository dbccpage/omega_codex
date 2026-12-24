import json
import pytest
from omega_engine.controller import (run_loop, replay_receipts, call_with_retry,
                                     BudgetAccountant)
from omega_engine.engine import Seat, FakeProvider
from omega_engine.errors import Refusal, ProviderFailure
from omega_engine.gate import gate, FIXTURES
from omega_engine.verifiers import RationalIdentityChecker, IdentityChecker
TRUE="(x+1)**2 == x**2 + 2*x + 1"
FALSE="(x+1)**2 == x**2 + 1"
CHECKER=RationalIdentityChecker()
def verification(stmt,asserted=None):
    v={"claim_id":"C1","claim":{"kind":"rational_identity","statement":stmt},
       "witness":{"kind":"rational_identity","statement":stmt}}
    if asserted: v["asserted_verdict"]=asserted
    return v
def runner_from(outcomes,accountant=None):
    it=iter(outcomes)
    def run(rnd):
        if accountant is not None: accountant.reserve(1,0,label=f"round{rnd}")
        return next(it)
    return run
def out(stmt=None,new=0,portfolio=None,**kw):
    d={"new_checked_operons":new,"portfolio":portfolio}
    if stmt is not None: d["verification"]=verification(stmt)
    d.update(kw); return d
def loop(outcomes,*a,**kw):
    kw.setdefault("checker",CHECKER)
    if "accountant" not in kw:
        kw["accountant"]=BudgetAccountant(a[1] if len(a)>1 else 10,
                                         a[2] if len(a)>2 else 0)
    return run_loop(runner_from(outcomes,kw["accountant"]),*a,**kw)
def test_gate_fixtures():
    for verdict,eff,budget,stalled,diag,terminal in FIXTURES:
        assert gate(verdict,eff,budget,stalled,diag)["terminal"]==terminal
def test_gate_exhaustive_finite_domain():
    # 4 verdicts x 16 bool combos; independent spec; invalid inputs refused
    def spec(v,eff,budget,stalled,diag):
        if eff: return ("OPEN_OBSTRUCTION","effective_counter_witness","REJECT")
        if budget: return ("STALLED","budget_exhausted","REJECT")
        if stalled: return ("STALLED","stall_rule","REJECT")
        if v=="PASS": return ("VERIFIED","host_pass_no_effective_reject","ACCEPT")
        return ("DIAGNOSTIC_ONLY","diagnostic_or_inconclusive","REJECT")
    n=0
    for v in ("PASS","FAIL","INCONCLUSIVE",None):
        for bits in range(16):
            eff,budget,stalled,diag=[bool(bits>>i & 1) for i in range(4)]
            g=gate(v,eff,budget,stalled,diag)
            assert (g["terminal"],g["reason"],g["host_disposition"])==spec(v,eff,budget,stalled,diag)
            assert g["authority_effect"] is None; n+=1
    assert n==64
    for bad in ["pass","VERIFIED",True,1,[]]:
        with pytest.raises(Refusal): gate(bad)
    for bad in [1,"yes",None]:
        with pytest.raises(Refusal): gate("PASS",effective_reject=bad)
def test_verified_only_on_host_checker_pass():
    assert loop([out(TRUE,new=1)],5,10,0)["terminal"]=="VERIFIED"
    assert loop([out(FALSE,effective_reject=True)],5,10,0)["terminal"]=="OPEN_OBSTRUCTION"
    assert loop([out(FALSE,diagnostic=True)],5,10,0)["terminal"]=="DIAGNOSTIC_ONLY"
def test_identity_checker_synthetic_never_verifies():
    acc=BudgetAccountant(10,0)
    def run(rnd):
        acc.reserve(1)
        return {"verification":{"claim_id":"C","claim":{"kind":"x"},
                                "witness":{"asserted_verdict":"PASS"}}}
    r=run_loop(run,5,10,0,checker=IdentityChecker(),accountant=acc)
    assert r["terminal"]=="DIAGNOSTIC_ONLY" and r["reason"]=="synthetic_plumbing_only"
def test_no_host_accounting_never_verifies():
    r=run_loop(lambda rnd:{"verification":verification(TRUE),"calls_used":0},
               5,10,0,checker=CHECKER)
    assert r["terminal"]=="DIAGNOSTIC_ONLY" and r["reason"]=="host_accounting_absent"
    assert r["accounting_source"]=="runner_asserted"
def test_stall_rule_k_rounds():
    r=loop([out(FALSE,portfolio=["a",None,None])]*5,5,10,0,stall_k=3)
    assert r["terminal"]=="STALLED" and r["rounds"]==3
def test_budget_exhaustion_is_stalled_never_verified():
    acc=BudgetAccountant(3,0)
    outcomes=[out(FALSE,new=1),out(TRUE,new=1)]
    it=iter(outcomes)
    def run(rnd):
        acc.reserve(2,0,label="two calls")  # second round exceeds: refused pre-call
        return next(it)
    with pytest.raises(Refusal) as e:
        run_loop(run,5,3,0,checker=CHECKER,accountant=acc)
    assert e.value.code=="BUDGET_INSUFFICIENT" and acc.spent_calls==2
def test_replay_levels_distinct(tmp_path):
    p=tmp_path/"receipts.jsonl"
    r=loop([out(FALSE,new=1),out(TRUE,new=1)],5,10,0,receipts_path=p)
    assert r["terminal"]=="VERIFIED"
    plain=replay_receipts(p)
    assert plain["verification_level"]=="TRANSITION_REPLAYED"
    assert plain["receipt_consistent"] and plain["transition_replayed"]
    assert not plain["checker_reexecuted"]
    full=replay_receipts(p,checker=CHECKER)
    assert full["verification_level"]=="CHECKER_REEXECUTED" and full["checker_reexecuted"]
def _rechain(path,mutate):
    import hashlib
    lines=[json.loads(l) for l in path.read_text().splitlines()]
    mutate(lines)
    prev="0"*64
    for rec in lines:
        rec["prev_hash"]=prev
        rec["record_hash"]=hashlib.sha256(json.dumps(
            {k:v for k,v in rec.items() if k!="record_hash"},
            sort_keys=True,separators=(",",":")).encode()).hexdigest()
        prev=rec["record_hash"]
    path.write_text("\n".join(json.dumps(r,sort_keys=True) for r in lines)+"\n")
def test_tampered_receipt_refused(tmp_path):
    p=tmp_path/"receipts.jsonl"
    loop([out(FALSE,portfolio=["a",None,None])]*3,5,10,0,stall_k=3,receipts_path=p)
    lines=p.read_text().splitlines()
    rec=json.loads(lines[1]); rec["new_checked_operons"]=99
    lines[1]=json.dumps(rec,sort_keys=True); p.write_text("\n".join(lines)+"\n")
    with pytest.raises(Refusal) as e: replay_receipts(p)
    assert e.value.code=="RECEIPT_TAMPERED"
def test_fabricated_self_consistent_receipt_never_checker_reexecuted(tmp_path):
    # Forge a fully self-consistent VERIFIED receipt for a FALSE claim,
    # re-chaining hashes: transition replay passes, checker reexecution
    # exposes it as UNVERIFIED.
    p=tmp_path/"receipts.jsonl"
    loop([out(TRUE,new=1)],5,10,0,receipts_path=p)
    def forge(lines):
        from omega_engine.verifiers import VerificationRequest
        ver=lines[1]["verification"]
        for part in ("request","result"):
            ver[part]["claim"]["statement"]=FALSE
            ver[part]["witness"]["statement"]=FALSE
        # attacker recomputes request_id + hash chain consistently
        ver["result"]["request_id"]=VerificationRequest.from_dict(ver["request"]).request_id
    _rechain(p,forge)
    assert replay_receipts(p)["verification_level"]=="TRANSITION_REPLAYED"
    full=replay_receipts(p,checker=CHECKER)
    assert full["verification_level"]=="UNVERIFIED" and not full["checker_reexecuted"]
    assert full["mismatches"]
def test_fabricated_pass_terminal_refused(tmp_path):
    p=tmp_path/"receipts.jsonl"
    loop([out(FALSE,diagnostic=True)],5,10,0,receipts_path=p)
    _rechain(p,lambda lines: lines[1].update(terminal="VERIFIED"))
    with pytest.raises(Refusal) as e: replay_receipts(p)
    assert e.value.code in ("RECEIPT_TERMINAL_MISMATCH","RECEIPT_UNAUTHENTICATED")
def test_retry_limit_3_and_budget_reservation():
    seat=Seat("constructor","m")
    flaky=FakeProvider({"constructor":[ProviderFailure("empty_content","x"),
                                       ProviderFailure("provider_error","y"),"ok reply"]})
    acc=BudgetAccountant(3,0)
    reply,attempts=call_with_retry(flaky,seat,"p",accountant=acc)
    assert reply.text=="ok reply" and attempts==3 and acc.spent_calls==3
    dead=FakeProvider({"constructor":[ProviderFailure("empty_content","x")]*5})
    acc2=BudgetAccountant(2,0)
    with pytest.raises(Refusal) as e: call_with_retry(dead,seat,"p",accountant=acc2)
    assert e.value.code=="BUDGET_INSUFFICIENT"
    assert len(dead.calls)==2  # invocation count never exceeds host limit
def test_fabricated_runner_verdict_refused():
    with pytest.raises(Refusal) as e:
        run_loop(lambda rnd:{"harness_verdict":"PASS","calls_used":1},5,10,0)
    assert e.value.code=="VERDICT_UNAUTHENTICATED"
    with pytest.raises(Refusal) as e:
        run_loop(lambda rnd:{"verifier_input":"PASS"},5,10,0,checker=CHECKER)
    assert e.value.code=="VERDICT_UNAUTHENTICATED"
    # false claim + asserted PASS: host checker decides, mismatch refused
    acc=BudgetAccountant(10,0)
    def run(rnd):
        acc.reserve(1)
        return {"verification":verification(FALSE,asserted="PASS")}
    with pytest.raises(Refusal) as e:
        run_loop(run,5,10,0,checker=CHECKER,accountant=acc)
    assert e.value.code=="VERDICT_MISMATCH"
    # effective reject without VALID_COUNTEREXAMPLE (unrelated witness) refused
    acc=BudgetAccountant(10,0)
    def run2(rnd):
        acc.reserve(1)
        return {"verification":{"claim_id":"C1",
                "claim":{"kind":"rational_identity","statement":FALSE},
                "witness":{"kind":"rational_identity","statement":"1 == 1"}},
                "effective_reject":True}
    with pytest.raises(Refusal) as e:
        run_loop(run2,5,10,0,checker=CHECKER,accountant=acc)
    assert e.value.code=="EFFECTIVE_REJECT_UNAUTHENTICATED"
def test_replay_verified_without_bound_record_refused(tmp_path):
    p=tmp_path/"receipts.jsonl"
    loop([out(TRUE,new=1)],5,10,0,receipts_path=p)
    _rechain(p,lambda lines: lines[1].update(verification=None,verdict_source="none"))
    with pytest.raises(Refusal) as e: replay_receipts(p)
    assert e.value.code=="RECEIPT_UNAUTHENTICATED"
