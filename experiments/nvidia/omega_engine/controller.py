"""Stage 5: multi-round loop, terminals, receipt replay. AuthorityEffect: None.
holds_on: budget in exact int calls/cost units; per-call retry limit 3 on
provider failure/empty content; terminals only via gate() on host inputs
(VERIFIED only host PASS + no effective reject; OPEN_OBSTRUCTION only effective
witness; DIAGNOSTIC_ONLY inconclusive/diagnostic; STALLED stall rule K rounds
with no new checked operon and no portfolio change, or budget exhaustion).
Receipts are hash-chained JSONL; replay recomputes the terminal and refuses
tampering. Hashes index records; they do not prove a checker ran.
Verdict authority: the runner supplies only `verifier_input` (the payload);
the controller itself runs the host-supplied `verify` callable on it and the
gate consumes that result. A runner-supplied `harness_verdict` without a
host verifier, or one disagreeing with the host result, is refused
(VERDICT_UNAUTHENTICATED / VERDICT_MISMATCH); an effective reject likewise
requires a host FAIL. Receipts record `verdict_source` per round, and replay
refuses VERIFIED / OPEN_OBSTRUCTION terminals with no host-verifier round.
Does not establish: that the host `verify` callable is a sound checker for
the payload — that binding is the caller's, named via `verifier_name`.
"""
from __future__ import annotations
import hashlib, json
from pathlib import Path
from .errors import Refusal, ProviderFailure, require_int
from .gate import gate
def call_with_retry(provider, seat, prompt, retry_limit=3):
    if type(retry_limit) is not int or retry_limit<1: raise Refusal("RETRY_LIMIT","int >= 1")
    last=None
    for attempt in range(1,retry_limit+1):
        try:
            reply=provider.call(seat,prompt)
            if not getattr(reply,"text","").strip():
                raise ProviderFailure("empty_content",seat.name)
            return reply,attempt
        except ProviderFailure as e: last=e
    raise last
def _canon(d): return json.dumps(d,sort_keys=True,separators=(",",":"),default=str)
def _hash(d): return hashlib.sha256(_canon(d).encode()).hexdigest()
def _host_verdict(out, verify, verifier_name):
    """Return (verdict, verdict_source). Runner assertions never authorize."""
    claimed=out.get("harness_verdict")
    if "verifier_input" not in out:
        if claimed is not None:
            raise Refusal("VERDICT_UNAUTHENTICATED",
                          "runner-supplied harness_verdict without verifier_input/host verifier")
        return None,"none"
    if verify is None:
        raise Refusal("VERDICT_UNAUTHENTICATED",
                      "verifier_input supplied but no host verify callable wired")
    result=verify(out["verifier_input"])
    verdict=getattr(result,"verdict",result)
    if verdict not in ("PASS","FAIL","INCONCLUSIVE"):
        raise Refusal("VERDICT_UNAUTHENTICATED",f"host verifier returned {verdict!r}")
    if claimed is not None and claimed!=verdict:
        raise Refusal("VERDICT_MISMATCH",
                      f"runner claimed {claimed!r}, host verifier returned {verdict!r}")
    name=verifier_name or getattr(verify,"__qualname__","verify")
    return verdict,f"host_verifier:{name}"
def run_loop(runner, max_rounds, budget_calls, budget_cost_units, stall_k=3, receipts_path=None,
             verify=None, verifier_name=None):
    for n,v in [("max_rounds",max_rounds),("budget_calls",budget_calls),("budget_cost_units",budget_cost_units),("stall_k",stall_k)]:
        require_int(v,n)
        if v<0 or (n in ("max_rounds","stall_k") and v<1): raise Refusal("RANGE_ERROR",n)
    records=[{"type":"header","max_rounds":max_rounds,"budget_calls":budget_calls,
              "budget_cost_units":budget_cost_units,"stall_k":stall_k,"authority_effect":None}]
    spent_calls=spent_cost=0; since_progress=0; prev_portfolio=None; terminal=None; reason=""
    for rnd in range(1,max_rounds+1):
        if spent_calls>=budget_calls or spent_cost>=budget_cost_units and budget_cost_units>0:
            g=gate(None,budget_exhausted=True); terminal,reason=g["terminal"],g["reason"]
            records.append({"type":"round","round":rnd,"harness_verdict":None,"verdict_source":"none","effective_reject":False,
                            "new_checked_operons":0,"portfolio":prev_portfolio,"diagnostic":False,
                            "calls_used":0,"cost_units":0,"budget_exhausted":True,"stalled":False,
                            "terminal":terminal,"reason":reason})
            break
        out=runner(rnd)
        if not isinstance(out,dict): raise Refusal("RUNNER_OUTPUT","runner must return a mapping")
        verdict,verdict_source=_host_verdict(out,verify,verifier_name)
        if out.get("effective_reject") and verdict!="FAIL":
            raise Refusal("EFFECTIVE_REJECT_UNAUTHENTICATED",
                          "effective_reject requires a host-verifier FAIL this round")
        calls=require_int(out.get("calls_used",0),"calls_used"); cost=require_int(out.get("cost_units",0),"cost_units")
        if calls<0 or cost<0: raise Refusal("RANGE_ERROR","negative usage")
        spent_calls+=calls; spent_cost+=cost
        new_checked=require_int(out.get("new_checked_operons",0),"new_checked_operons")
        portfolio=out.get("portfolio")
        progress=new_checked>0 or (prev_portfolio is not None and portfolio!=prev_portfolio)
        since_progress=0 if progress else since_progress+1
        prev_portfolio=portfolio
        budget_exhausted=spent_calls>=budget_calls or (budget_cost_units>0 and spent_cost>=budget_cost_units)
        stalled=since_progress>=stall_k
        g=gate(verdict,effective_reject=bool(out.get("effective_reject",False)),
               budget_exhausted=budget_exhausted,stalled=stalled,
               diagnostic=bool(out.get("diagnostic",False)))
        # budget exhaustion must not mask an already-decided obstruction/verified this round:
        # gate precedence already puts obstruction first; VERIFIED vs budget: budget wins per spec
        # only when the round itself did not produce the PASS within budget.
        if budget_exhausted and verdict=="PASS" and not out.get("effective_reject"):
            g=gate("PASS",budget_exhausted=(spent_calls>budget_calls or spent_cost>budget_cost_units))
        terminal,reason=g["terminal"],g["reason"]
        records.append({"type":"round","round":rnd,"harness_verdict":verdict,
                        "verdict_source":verdict_source,
                        "effective_reject":bool(out.get("effective_reject",False)),
                        "new_checked_operons":new_checked,"portfolio":portfolio,
                        "diagnostic":bool(out.get("diagnostic",False)),
                        "calls_used":calls,"cost_units":cost,
                        "budget_exhausted":budget_exhausted,"stalled":stalled,
                        "claim_ids":out.get("claim_ids",[]),
                        "terminal":terminal,"reason":reason})
        if terminal in ("VERIFIED","OPEN_OBSTRUCTION","STALLED"): break
        if terminal=="DIAGNOSTIC_ONLY" and (out.get("diagnostic") or rnd==max_rounds): break
    else:
        if terminal is None: terminal,reason="STALLED","max_rounds"
    if terminal=="DIAGNOSTIC_ONLY" and records[-1].get("round",0)<max_rounds and not records[-1].get("diagnostic"):
        terminal,reason="STALLED","max_rounds"
    # hash chain
    prev="0"*64; chained=[]
    for r in records:
        r=dict(r); r["prev_hash"]=prev; r["record_hash"]=_hash({k:v for k,v in r.items() if k!="record_hash"})
        prev=r["record_hash"]; chained.append(r)
    if receipts_path:
        Path(receipts_path).write_text("\n".join(_canon(r) for r in chained)+"\n",encoding="utf-8")
    return {"terminal":terminal,"reason":reason,"rounds":len(chained)-1,
            "spent_calls":spent_calls,"spent_cost_units":spent_cost,
            "records":chained,"authority_effect":None}
def replay_receipts(path):
    lines=[l for l in Path(path).read_text(encoding="utf-8").splitlines() if l.strip()]
    if not lines: raise Refusal("RECEIPT_EMPTY","no records")
    try: records=[json.loads(l) for l in lines]
    except Exception as e: raise Refusal("RECEIPT_PARSE",str(e)) from e
    prev="0"*64
    for r in records:
        if r.get("prev_hash")!=prev: raise Refusal("RECEIPT_TAMPERED","hash chain broken")
        expect=_hash({k:v for k,v in r.items() if k!="record_hash"})
        if r.get("record_hash")!=expect: raise Refusal("RECEIPT_TAMPERED","record hash mismatch")
        prev=r["record_hash"]
    header=records[0]
    if header.get("type")!="header": raise Refusal("RECEIPT_SHAPE","first record must be header")
    rounds=[r for r in records[1:] if r.get("type")=="round"]
    if not rounds: raise Refusal("RECEIPT_SHAPE","no round records")
    # recompute stall/budget/terminal from recorded host inputs
    spent_calls=spent_cost=since=0; prev_portfolio=None; terminal=None
    for r in rounds:
        spent_calls+=r["calls_used"]; spent_cost+=r["cost_units"]
        progress=r["new_checked_operons"]>0 or (prev_portfolio is not None and r.get("portfolio")!=prev_portfolio)
        since=0 if progress else since+1; prev_portfolio=r.get("portfolio")
        stalled=since>=header["stall_k"]
        budget_exhausted=spent_calls>=header["budget_calls"] or (header["budget_cost_units"]>0 and spent_cost>=header["budget_cost_units"])
        if r["calls_used"]==0 and r.get("budget_exhausted"):
            g=gate(None,budget_exhausted=True)
        elif budget_exhausted and r.get("harness_verdict")=="PASS" and not r.get("effective_reject"):
            g=gate("PASS",budget_exhausted=(spent_calls>header["budget_calls"] or spent_cost>header["budget_cost_units"]))
        else:
            g=gate(r.get("harness_verdict"),effective_reject=r.get("effective_reject",False),
                   budget_exhausted=budget_exhausted,stalled=stalled,diagnostic=r.get("diagnostic",False))
        if g["terminal"]!=r.get("terminal"):
            raise Refusal("RECEIPT_TERMINAL_MISMATCH",
                          f"round {r.get('round')}: recorded {r.get('terminal')} recomputed {g['terminal']}")
        terminal=g["terminal"]
    # Hash-chain + recomputation establish internal consistency only. A
    # VERIFIED / OPEN_OBSTRUCTION terminal additionally needs a recorded
    # host-verifier round; runner-asserted verdicts (incl. pre-repair
    # receipts with no verdict_source) do not authorize it on replay.
    def host_round(v):
        return any(r.get("harness_verdict")==v and
                   str(r.get("verdict_source","")).startswith("host_verifier:")
                   for r in rounds)
    if terminal=="VERIFIED" and not host_round("PASS"):
        raise Refusal("RECEIPT_UNAUTHENTICATED","VERIFIED without a host-verifier PASS round")
    if terminal=="OPEN_OBSTRUCTION" and not (
            host_round("FAIL") and any(r.get("effective_reject") for r in rounds)):
        raise Refusal("RECEIPT_UNAUTHENTICATED",
                      "OPEN_OBSTRUCTION without a host-verifier FAIL + effective reject")
    return {"terminal":terminal,"rounds":len(rounds),"authority_effect":None}
