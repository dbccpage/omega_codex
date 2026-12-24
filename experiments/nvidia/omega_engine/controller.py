"""Stage 5: multi-round loop, terminals, receipt replay. AuthorityEffect: None.
holds_on: budget is host-owned accounting (BudgetAccountant reserves
before every provider call, retries/fallbacks/failed attempts included;
runner-reported counts are labelled runner_asserted and never authorize).
VERIFIED requires a non-synthetic host-selected checker PASS on an
explicit bound VerificationRequest plus host accounting; OPEN_OBSTRUCTION
requires FAIL with rejection_class VALID_COUNTEREXAMPLE. Synthetic
identity results and runner-asserted verdicts never move a terminal.
Receipt levels are distinct and non-interchangeable: RECEIPT_CONSISTENT
(hash chain), TRANSITION_REPLAYED (terminal recomputed), CHECKER_REEXECUTED
(host checker re-ran recorded requests and matched), UNVERIFIED. Hashes
are indexes, not provenance; a fabricated self-consistent receipt is at
most TRANSITION_REPLAYED and never CHECKER_REEXECUTED.
Does not establish: that the original run happened as recorded.
"""
from __future__ import annotations
import hashlib, json
from pathlib import Path
from .errors import Refusal, ProviderFailure, require_int, MAX_TEXT
from .gate import gate
from .verifiers import (VerificationRequest, VerificationResult, canonical,
    canonical_json, REFUTATION_OUTCOMES, status_fields)
class BudgetAccountant:
    """Host-owned pre-call reservation. cost_units are exact accounting
    units, not currency; token_units are a separate budget dimension."""
    def __init__(self,max_calls,max_cost_units=0,max_token_units=0):
        for n,v in [("max_calls",max_calls),("max_cost_units",max_cost_units),
                    ("max_token_units",max_token_units)]:
            require_int(v,n)
            if v<0: raise Refusal("RANGE_ERROR",n)
        self.max_calls=max_calls; self.max_cost_units=max_cost_units
        self.max_token_units=max_token_units
        self.spent_calls=0; self.spent_cost_units=0; self.spent_token_units=0
        self.ledger=[]
    def reserve(self,calls=1,cost_units=0,token_units=0,label=""):
        for n,v in [("calls",calls),("cost_units",cost_units),("token_units",token_units)]:
            require_int(v,n)
            if v<0: raise Refusal("RANGE_ERROR",n)
        if (self.spent_calls+calls>self.max_calls
                or self.spent_cost_units+cost_units>self.max_cost_units
                or self.spent_token_units+token_units>self.max_token_units):
            raise Refusal("BUDGET_INSUFFICIENT",
                f"reserve calls={calls} cost_units={cost_units} token_units={token_units} "
                f"exceeds host budget spent=({self.spent_calls},{self.spent_cost_units},"
                f"{self.spent_token_units}) max=({self.max_calls},{self.max_cost_units},"
                f"{self.max_token_units}); no call made")
        self.spent_calls+=calls; self.spent_cost_units+=cost_units
        self.spent_token_units+=token_units
        entry={"label":label,"calls":calls,"cost_units":cost_units,
               "token_units":token_units,"cost_unit_kind":"accounting_units_not_currency",
               "authority_effect":None}
        self.ledger.append(entry); return entry
    @property
    def exhausted(self):
        return (self.spent_calls>=self.max_calls
                or (self.max_cost_units>0 and self.spent_cost_units>=self.max_cost_units)
                or (self.max_token_units>0 and self.spent_token_units>=self.max_token_units))
    def snapshot(self):
        return {"spent_calls":self.spent_calls,"spent_cost_units":self.spent_cost_units,
                "spent_token_units":self.spent_token_units,
                "max_calls":self.max_calls,"max_cost_units":self.max_cost_units,
                "max_token_units":self.max_token_units,
                "cost_unit_kind":"accounting_units_not_currency","authority_effect":None}
def call_with_retry(provider, seat, prompt, retry_limit=3, accountant=None, cost_units=0):
    if type(retry_limit) is not int or retry_limit<1: raise Refusal("RETRY_LIMIT","int >= 1")
    last=None
    for attempt in range(1,retry_limit+1):
        if accountant is not None:
            accountant.reserve(1,cost_units,0,label=f"retry:{seat.name}:{attempt}")
        try:
            reply=provider.call(seat,prompt)
            if not getattr(reply,"text","").strip():
                raise ProviderFailure("empty_content",seat.name)
            return reply,attempt
        except ProviderFailure as e: last=e
    raise last
def _canon(d): return canonical_json(d)
def _hash(d): return hashlib.sha256(_canon(d).encode()).hexdigest()
def _verify_round(out, checker):
    """Return (gate_verdict, record_fields). Runner assertions never authorize."""
    if "harness_verdict" in out or "verifier_input" in out:
        raise Refusal("VERDICT_UNAUTHENTICATED",
            "runner-supplied harness_verdict/verifier_input is not a bound verification request")
    ver=out.get("verification")
    if ver is None:
        return None,{"verification":None,"verdict_source":"none","synthetic":False,
                     "rejection_class":None,"outcome":"INCONCLUSIVE"}
    if checker is None:
        raise Refusal("VERDICT_UNAUTHENTICATED","verification supplied but no host checker wired")
    if not isinstance(ver,dict): raise Refusal("VERIFICATION_SHAPE","verification must be mapping")
    request=checker.request(ver.get("claim_id"),ver.get("claim"),ver.get("witness"))
    result=checker.check(request)
    if not isinstance(result,VerificationResult) or not result.binds(request):
        raise Refusal("VERDICT_UNAUTHENTICATED","checker result not bound to exact request")
    asserted=ver.get("asserted_verdict")
    if asserted is not None and asserted!=result.verdict:
        raise Refusal("VERDICT_MISMATCH",
                      f"runner asserted {asserted!r}, host checker returned {result.verdict!r}")
    gate_verdict="INCONCLUSIVE" if result.synthetic else result.verdict
    return gate_verdict,{"verification":{"request":request.to_dict(),"result":result.to_dict()},
        "verdict_source":f"host_checker:{checker.name}@{checker.version}",
        "synthetic":result.synthetic,"rejection_class":result.rejection_class,
        "outcome":result.outcome,"host_verdict":result.verdict}
def run_loop(runner, max_rounds, budget_calls, budget_cost_units, stall_k=3, receipts_path=None,
             checker=None, accountant=None, run_binding=None, budget_token_units=0,
             execution_origin="SYNTHETIC"):
    for n,v in [("max_rounds",max_rounds),("budget_calls",budget_calls),
                ("budget_cost_units",budget_cost_units),("stall_k",stall_k),
                ("budget_token_units",budget_token_units)]:
        require_int(v,n)
        if v<0 or (n in ("max_rounds","stall_k") and v<1): raise Refusal("RANGE_ERROR",n)
    if accountant is not None and (accountant.max_calls!=budget_calls
            or accountant.max_cost_units!=budget_cost_units
            or accountant.max_token_units!=budget_token_units):
        raise Refusal("BUDGET_MISMATCH","accountant maxima must equal loop budgets")
    if execution_origin not in ("SYNTHETIC","LIVE","HOST"):
        raise Refusal("EXECUTION_ORIGIN",str(execution_origin))
    accounting_source="host_accountant" if accountant is not None else "runner_asserted"
    records=[{"type":"header","max_rounds":max_rounds,"budget_calls":budget_calls,
              "budget_cost_units":budget_cost_units,"budget_token_units":budget_token_units,
              "stall_k":stall_k,"accounting_source":accounting_source,
              "checker":({"name":checker.name,"version":checker.version,
                          "config":checker.config,"synthetic":checker.synthetic}
                         if checker else None),
              "run_binding":canonical(run_binding) if run_binding else None,
              "execution_origin":execution_origin,
              "research_status":"NOT_ESTABLISHED","authority_effect":None}]
    spent_calls=spent_cost=0; since_progress=0; prev_portfolio=None; terminal=None; reason=""
    for rnd in range(1,max_rounds+1):
        pre_exhausted=(accountant.exhausted if accountant is not None
                       else spent_calls>=budget_calls)
        if pre_exhausted and rnd>1 or (accountant is not None and accountant.exhausted
                                       and accountant.spent_calls>0):
            g=gate(None,budget_exhausted=True); terminal,reason=g["terminal"],g["reason"]
            records.append({"type":"round","round":rnd,"harness_verdict":None,
                "host_verdict":None,"verdict_source":"none","synthetic":False,
                "rejection_class":None,"verification":None,"effective_reject":False,
                "new_checked_operons":0,"portfolio":prev_portfolio,"diagnostic":False,
                "calls_used":0,"cost_units":0,"token_units":0,
                "accounting":accountant.snapshot() if accountant else None,
                "budget_exhausted":True,"stalled":False,"terminal":terminal,"reason":reason,
                "execution_origin":execution_origin,"research_status":"NOT_ESTABLISHED",
                "authority_effect":None})
            break
        out=runner(rnd)
        if not isinstance(out,dict): raise Refusal("RUNNER_OUTPUT","runner must return a mapping")
        verdict,fields=_verify_round(out,checker)
        effective=bool(out.get("effective_reject",False))
        if effective and not (fields.get("host_verdict")=="FAIL"
                              and fields.get("outcome") in REFUTATION_OUTCOMES
                              and not fields.get("synthetic")):
            raise Refusal("EFFECTIVE_REJECT_UNAUTHENTICATED",
                "effective_reject requires host FAIL with typed refutation "
                "outcome IDENTITY_REFUTED/COUNTEREXAMPLE_CHECKED")
        runner_calls=require_int(out.get("calls_used",0),"calls_used")
        runner_cost=require_int(out.get("cost_units",0),"cost_units")
        if runner_calls<0 or runner_cost<0: raise Refusal("RANGE_ERROR","negative usage")
        if accountant is not None:
            calls,cost=accountant.spent_calls-spent_calls,accountant.spent_cost_units-spent_cost
            spent_calls,spent_cost=accountant.spent_calls,accountant.spent_cost_units
        else:
            calls,cost=runner_calls,runner_cost
            spent_calls+=calls; spent_cost+=cost
        new_checked=require_int(out.get("new_checked_operons",0),"new_checked_operons")
        if new_checked<0: raise Refusal("RANGE_ERROR","new_checked_operons")
        portfolio=out.get("portfolio")
        progress=new_checked>0 or (prev_portfolio is not None and portfolio!=prev_portfolio)
        since_progress=0 if progress else since_progress+1
        prev_portfolio=portfolio
        budget_exhausted=(accountant.exhausted if accountant is not None
            else spent_calls>=budget_calls or (budget_cost_units>0 and spent_cost>=budget_cost_units))
        over=(accountant.spent_calls>budget_calls or accountant.spent_cost_units>budget_cost_units
              if accountant is not None else spent_calls>budget_calls or spent_cost>budget_cost_units)
        stalled=since_progress>=stall_k
        gate_verdict=verdict; downgrade=None
        if verdict=="PASS" and accountant is None:
            gate_verdict="INCONCLUSIVE"; downgrade="host_accounting_absent"
        if fields.get("synthetic") and fields.get("host_verdict")=="PASS":
            downgrade="synthetic_plumbing_only"
        g=gate(gate_verdict,effective_reject=effective,
               budget_exhausted=budget_exhausted and (over or gate_verdict!="PASS"),
               stalled=stalled,diagnostic=bool(out.get("diagnostic",False)))
        terminal,reason=g["terminal"],(downgrade or g["reason"])
        records.append({"type":"round","round":rnd,"harness_verdict":gate_verdict,
            "host_verdict":fields.get("host_verdict"),
            "verdict_source":fields["verdict_source"],"synthetic":fields["synthetic"],
            "rejection_class":fields["rejection_class"],"outcome":fields.get("outcome"),
            "verification":fields["verification"],
            "effective_reject":effective,"new_checked_operons":new_checked,
            "portfolio":portfolio,"diagnostic":bool(out.get("diagnostic",False)),
            "calls_used":calls,"cost_units":cost,
            "token_units":accountant.spent_token_units if accountant else 0,
            "runner_asserted_calls":runner_calls,"runner_asserted_cost_units":runner_cost,
            "accounting":accountant.snapshot() if accountant else None,
            "budget_exhausted":budget_exhausted,"stalled":stalled,
            "claim_ids":out.get("claim_ids",[]),"terminal":terminal,"reason":reason})
        if terminal in ("VERIFIED","OPEN_OBSTRUCTION","STALLED"): break
        if terminal=="DIAGNOSTIC_ONLY" and (out.get("diagnostic") or rnd==max_rounds
                                            or downgrade): break
    else:
        if terminal is None: terminal,reason="STALLED","max_rounds"
    if terminal=="DIAGNOSTIC_ONLY" and records[-1].get("round",0)<max_rounds \
            and not records[-1].get("diagnostic") and records[-1].get("reason")=="diagnostic_or_inconclusive":
        terminal,reason="STALLED","max_rounds"
    prev="0"*64; chained=[]
    for r in records:
        r=dict(r); r["prev_hash"]=prev; r["record_hash"]=_hash({k:v for k,v in r.items() if k!="record_hash"})
        prev=r["record_hash"]; chained.append(r)
    if receipts_path:
        Path(receipts_path).write_text("\n".join(_canon(r) for r in chained)+"\n",encoding="utf-8")
    last_outcome=next((r.get("outcome") for r in reversed(chained)
                       if r.get("outcome")),None) or "INCONCLUSIVE"
    fields=status_fields(last_outcome,
        synthetic=(execution_origin=="SYNTHETIC"),
        execution_origin=execution_origin)
    return {"terminal":terminal,"reason":reason,"rounds":len(chained)-1,
            "spent_calls":spent_calls,"spent_cost_units":spent_cost,
            "accounting_source":accounting_source,"outcome":last_outcome,
            **fields,"records":chained}
def replay_receipts(path, checker=None):
    text=Path(path).read_text(encoding="utf-8")
    if len(text)>MAX_TEXT: raise Refusal("INPUT_TOO_LARGE","receipt file too large")
    lines=[l for l in text.splitlines() if l.strip()]
    if not lines: raise Refusal("RECEIPT_EMPTY","no records")
    try: records=[json.loads(l) for l in lines]
    except Exception as e: raise Refusal("RECEIPT_PARSE",str(e)) from e
    prev="0"*64
    for r in records:
        if not isinstance(r,dict): raise Refusal("RECEIPT_SHAPE","record must be mapping")
        if r.get("prev_hash")!=prev: raise Refusal("RECEIPT_TAMPERED","hash chain broken")
        if r.get("record_hash")!=_hash({k:v for k,v in r.items() if k!="record_hash"}):
            raise Refusal("RECEIPT_TAMPERED","record hash mismatch")
        prev=r["record_hash"]
    header=records[0]
    if header.get("type")!="header": raise Refusal("RECEIPT_SHAPE","first record must be header")
    for k in ("stall_k","budget_calls","budget_cost_units"):
        require_int(header.get(k),f"header.{k}")
    rounds=[r for r in records[1:] if r.get("type")=="round"]
    if not rounds or len(rounds)!=len(records)-1:
        raise Refusal("RECEIPT_SHAPE","records after header must be rounds")
    spent_calls=spent_cost=since=0; prev_portfolio=None; terminal=None
    for r in rounds:
        for k in ("calls_used","cost_units","new_checked_operons"):
            require_int(r.get(k),f"round.{k}")
            if r[k]<0: raise Refusal("RECEIPT_SHAPE",f"round.{k} negative")
        spent_calls+=r["calls_used"]; spent_cost+=r["cost_units"]
        progress=r["new_checked_operons"]>0 or (prev_portfolio is not None and r.get("portfolio")!=prev_portfolio)
        since=0 if progress else since+1; prev_portfolio=r.get("portfolio")
        stalled=since>=header["stall_k"]
        budget_exhausted=spent_calls>=header["budget_calls"] or \
            (header["budget_cost_units"]>0 and spent_cost>=header["budget_cost_units"])
        over=spent_calls>header["budget_calls"] or spent_cost>header["budget_cost_units"]
        if r["calls_used"]==0 and r.get("budget_exhausted") and r.get("harness_verdict") is None:
            g=gate(None,budget_exhausted=True)
        else:
            g=gate(r.get("harness_verdict"),effective_reject=r.get("effective_reject",False),
                   budget_exhausted=budget_exhausted and (over or r.get("harness_verdict")!="PASS"),
                   stalled=stalled,diagnostic=r.get("diagnostic",False))
        if g["terminal"]!=r.get("terminal"):
            raise Refusal("RECEIPT_TERMINAL_MISMATCH",
                          f"round {r.get('round')}: recorded {r.get('terminal')} recomputed {g['terminal']}")
        terminal=g["terminal"]
    # Bound verification records are required for authoritative terminals.
    def bound_round(verdict,need_counter=False):
        for r in rounds:
            ver=r.get("verification")
            if not isinstance(ver,dict): continue
            try:
                req=VerificationRequest.from_dict(ver.get("request") or {})
                res=VerificationResult.from_dict(ver.get("result") or {})
            except Refusal:
                continue
            if res.binds(req) and res.verdict==verdict and not res.synthetic \
                    and header.get("accounting_source")=="host_accountant" \
                    and (not need_counter or res.outcome in REFUTATION_OUTCOMES
                         or res.rejection_class=="VALID_COUNTEREXAMPLE"):
                return True
        return False
    if terminal=="VERIFIED" and not bound_round("PASS"):
        raise Refusal("RECEIPT_UNAUTHENTICATED",
                      "VERIFIED without bound non-synthetic host-checker PASS + host accounting")
    if terminal=="OPEN_OBSTRUCTION" and not bound_round("FAIL",need_counter=True):
        raise Refusal("RECEIPT_UNAUTHENTICATED",
                      "OPEN_OBSTRUCTION without bound typed refutation")
    level="TRANSITION_REPLAYED"; reexecuted=False; mismatches=[]
    if checker is not None:
        ver_rounds=[r for r in rounds if isinstance(r.get("verification"),dict)]
        if not ver_rounds:
            level="UNVERIFIED"; mismatches.append("no verification inputs recorded")
        else:
            ok=True
            for r in ver_rounds:
                ver=r["verification"]
                try:
                    req=VerificationRequest.from_dict(ver.get("request") or {})
                    recorded=VerificationResult.from_dict(ver.get("result") or {})
                except Refusal as e:
                    ok=False; mismatches.append(f"round {r.get('round')}: {e.code}"); continue
                if req.checker_name!=checker.name or req.checker_version!=checker.version \
                        or canonical(req.checker_config)!=canonical(checker.config):
                    ok=False; mismatches.append(f"round {r.get('round')}: checker identity/config mismatch")
                    continue
                fresh=checker.check(req)
                if not fresh.binds(req) or fresh.verdict!=recorded.verdict \
                        or fresh.rejection_class!=recorded.rejection_class \
                        or fresh.outcome!=recorded.outcome \
                        or fresh.synthetic!=recorded.synthetic:
                    ok=False; mismatches.append(
                        f"round {r.get('round')}: recorded {recorded.verdict}/"
                        f"{recorded.rejection_class} reexecuted {fresh.verdict}/{fresh.rejection_class}")
            reexecuted=ok
            level="CHECKER_REEXECUTED" if ok else "UNVERIFIED"
    last_outcome=next((r.get("outcome") for r in reversed(rounds)
                       if r.get("outcome")),None) or "INCONCLUSIVE"
    origin=header.get("execution_origin","SYNTHETIC")
    fields=status_fields(last_outcome,synthetic=(origin=="SYNTHETIC"),
                         execution_origin=origin,replay_level=level)
    return {"terminal":terminal,"rounds":len(rounds),
            "verification_level":level,"receipt_consistent":True,
            "transition_replayed":True,"checker_reexecuted":reexecuted,
            "outcome":last_outcome,**fields,
            "mismatches":mismatches,"header":header,"records":records,
            "run_binding":header.get("run_binding")}
