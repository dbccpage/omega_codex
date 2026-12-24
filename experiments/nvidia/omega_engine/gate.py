"""Stage 5/10 terminal+disposition gate (Python mirror of gate/ Rust crate).
AuthorityEffect: None. holds_on: inputs are host-derived booleans/verdicts only;
assertion-only rejects are not an input and therefore cannot move the result.
Does not establish: program equivalence with the Rust crate; agreement is
exhaustive over the finite domain (4 verdicts x 16 bool combos, invalid
inputs refused typed), checked separately in each language.
Precedence: effective obstruction > budget exhaustion > stall > host PASS >
diagnostic/inconclusive/FAIL-without-witness. Budget exhaustion is never VERIFIED.
"""
from __future__ import annotations
from .errors import Refusal
TERMINALS=("VERIFIED","OPEN_OBSTRUCTION","DIAGNOSTIC_ONLY","STALLED")
def gate(harness_verdict, effective_reject=False, budget_exhausted=False, stalled=False, diagnostic=False):
    if harness_verdict not in ("PASS","FAIL","INCONCLUSIVE",None):
        raise Refusal("GATE_INPUT", f"bad harness_verdict {harness_verdict!r}")
    for n,v in [("effective_reject",effective_reject),("budget_exhausted",budget_exhausted),("stalled",stalled),("diagnostic",diagnostic)]:
        if type(v) is not bool: raise Refusal("GATE_INPUT", f"{n} must be bool")
    if effective_reject: terminal,reason="OPEN_OBSTRUCTION","effective_counter_witness"
    elif budget_exhausted: terminal,reason="STALLED","budget_exhausted"
    elif stalled: terminal,reason="STALLED","stall_rule"
    elif harness_verdict=="PASS": terminal,reason="VERIFIED","host_pass_no_effective_reject"
    elif diagnostic or harness_verdict in ("INCONCLUSIVE","FAIL",None): terminal,reason="DIAGNOSTIC_ONLY","diagnostic_or_inconclusive"
    else: terminal,reason="DIAGNOSTIC_ONLY","diagnostic_or_inconclusive"
    return {"terminal":terminal,"reason":reason,
            "host_disposition":"ACCEPT" if terminal=="VERIFIED" else "REJECT",
            "authority_effect":None}
# Shared fixture table: (verdict, effective, budget, stalled, diagnostic, terminal)
FIXTURES=[
 ("PASS",False,False,False,False,"VERIFIED"),
 ("PASS",True,False,False,False,"OPEN_OBSTRUCTION"),
 ("PASS",False,True,False,False,"STALLED"),
 ("FAIL",True,False,False,False,"OPEN_OBSTRUCTION"),
 ("FAIL",False,False,False,False,"DIAGNOSTIC_ONLY"),
 ("INCONCLUSIVE",False,False,False,False,"DIAGNOSTIC_ONLY"),
 (None,False,False,True,False,"STALLED"),
 ("PASS",True,True,True,True,"OPEN_OBSTRUCTION"),
 (None,False,True,False,False,"STALLED"),
]
