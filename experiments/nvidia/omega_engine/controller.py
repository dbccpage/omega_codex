"""Stage 5: multi-round loop, terminals, receipt replay. AuthorityEffect: None.
holds_on: budget in exact int calls/cost units; per-call retry limit 3 on
provider failure/empty content; terminals only via gate() on host inputs
(VERIFIED only host PASS + no effective reject; OPEN_OBSTRUCTION only effective
witness; DIAGNOSTIC_ONLY inconclusive/diagnostic; STALLED stall rule K rounds
with no new checked operon and no portfolio change, or budget exhaustion).
Receipts are hash-chained JSONL; replay recomputes the terminal and refuses
tampering. Hashes index records; they do not prove a checker ran.
Does not establish: that runner-supplied verdicts came from a real harness;
binding runner to stage-6 verifiers is the caller's wiring, recorded per round.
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
def run_loop(runner, max_rounds, budget_calls, budget_cost_units, stall_k=3, receipts_path=None):
    for n,v in [("max_rounds",max_rounds),("budget_calls",budget_calls),("budget_cost_units",budget_cost_units),("stall_k",stall_k)]:
        require_int(v,n)
        if v<0 or (n in ("max_rounds","stall_k") and v<1): raise Refusal("RANGE_ERROR",n)
    records=[{"type":"header","max_rounds":max_rounds,"budget_calls":budget_calls,
              "budget_cost_units":budget_cost_units,"stall_k":stall_k,"authority_effect":None}]
    spent_calls=spent_cost=0; since_progress=0; prev_portfolio=None; terminal=None; reason=""
    for rnd in range(1,max_rounds+1):
        if spent_calls>=budget_calls or spent_cost>=budget_cost_units and budget_cost_units>0:
            g=gate(None,budget_exhausted=True); terminal,reason=g["terminal"],g["reason"]
            records.append({"type":"round","round":rnd,"harness_verdict":None,"effective_reject":False,
                            "new_checked_operons":0,"portfolio":prev_portfolio,"diagnostic":False,
                            "calls_used":0,"cost_units":0,"budget_exhausted":True,"stalled":False,
                            "terminal":terminal,"reason":reason})
            break
        out=runner(rnd)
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
        g=gate(out.get("harness_verdict"),effective_reject=bool(out.get("effective_reject",False)),
               budget_exhausted=budget_exhausted,stalled=stalled,
               diagnostic=bool(out.get("diagnostic",False)))
        # budget exhaustion must not mask an already-decided obstruction/verified this round:
        # gate precedence already puts obstruction first; VERIFIED vs budget: budget wins per spec
        # only when the round itself did not produce the PASS within budget.
        if budget_exhausted and out.get("harness_verdict")=="PASS" and not out.get("effective_reject"):
            g=gate("PASS",budget_exhausted=(spent_calls>budget_calls or spent_cost>budget_cost_units))
        terminal,reason=g["terminal"],g["reason"]
        records.append({"type":"round","round":rnd,"harness_verdict":out.get("harness_verdict"),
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
    return {"terminal":terminal,"rounds":len(rounds),"authority_effect":None}
