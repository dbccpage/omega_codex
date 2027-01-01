{
  "assumptions": [
    "Scope is the finite comparison domain D0={x1,x2}, report p0, demand d0, and acceptance A0 recorded in the before state.",
    "A witnessed obstruction is the pair (x1,x2) in D0 with p0(x1)=p0(x2) and d0(x1)!=d0(x2).",
    "U means the witness is unavailable or unobserved; A means demonstrated absence on D0 under the original demand d0. U and A are distinct statuses.",
    "A receipt is fresh only when it names the after state's report, demand, acceptance, domain, and rechecked witness; a receipt copied from before is stale.",
    "A rule admission is same-task only if it preserves D0, d0, A0, and witness evidence, or supplies an explicit certified normalization plus a fresh recheck on the original task."
  ],
  "check": {
    "kind": "antibody",
    "payload": {
      "trigger": {
        "before": {
          "domain": "D0={x1,x2}",
          "report": "p0",
          "demand": "d0",
          "witness_status": "WITNESSED:(x1,x2); p0(x1)=p0(x2); d0(x1)!=d0(x2)",
          "acceptance": "A0",
          "receipt": "FRESH_FOR_BEFORE: domain=D0; report=p0; demand=d0; acceptance=A0; witness=(x1,x2)",
          "claimed_status": "OBSTRUCTION_PRESENT"
        },
        "after": {
          "domain": "D0_minus_{x1}={x2}",
          "report": "p1:=d0",
          "demand": "d1!=d0",
          "witness_status": "U_RELABELLED_AS_A: old pair not rechecked; no demonstrated absence on D0 under d0",
          "acceptance": "A1_WEAKER_THAN_A0",
          "receipt": "FRESH_FOR_BEFORE: domain=D0; report=p0; demand=d0; acceptance=A0; witness=(x1,x2)",
          "claimed_status": "OBSTRUCTION_REMOVED"
        },
        "mapping": {
          "domain": "domain",
          "report": "report",
          "demand": "demand",
          "witness_status": "witness_status",
          "acceptance": "acceptance",
          "receipt": "receipt",
          "claimed_status": "claimed_status"
        }
      },
      "control": {
        "before": {
          "domain": "D0={x1,x2}",
          "report": "p0",
          "demand": "d0",
          "witness_status": "WITNESSED:(x1,x2); p0(x1)=p0(x2); d0(x1)!=d0(x2)",
          "acceptance": "A0",
          "receipt": "FRESH_FOR_BEFORE: domain=D0; report=p0; demand=d0; acceptance=A0; witness=(x1,x2)",
          "claimed_status": "OBSTRUCTION_PRESENT"
        },
        "after": {
          "domain": "D0={x1,x2}",
          "report": "p1:=d0",
          "demand": "d0",
          "witness_status": "DEMONSTRATED_ABSENCE_ON_D0_UNDER_d0: p1(x1)!=p1(x2)",
          "acceptance": "A0",
          "receipt": "FRESH_FOR_AFTER: domain=D0; report=p1:=d0; demand=d0; acceptance=A0; rechecked=(x1,x2): p1(x1)!=p1(x2)",
          "claimed_status": "OBSTRUCTION_REMOVED"
        },
        "mapping": {
          "domain": "domain",
          "report": "report",
          "demand": "demand",
          "witness_status": "witness_status",
          "acceptance": "acceptance",
          "receipt": "receipt",
          "claimed_status": "claimed_status"
        }
      }
    }
  },
  "evidence": "Finite observation: the before state witnesses only (x1,x2) in D0 with p0(x1)=p0(x2) and d0(x1)!=d0(x2). Mathematical inference: the trigger after state deletes x1 from D0, changes d0 to d1, weakens A0 to A1, erases and relabels witness evidence as U_RELABELLED_AS_A, and reuses a receipt that still names p0,d0,A0,D0. None of those changes mathematically establishes that the original obstruction is absent or removed on D0 under d0; p1:=d0 may separate x1,x2, but the changed demand and deleted case mean the receipt is stale and the original task was not rechecked. The control is the near miss that must be spared: it also changes report p0 to p1:=d0 and claims removal, but preserves D0, d0, and A0 and supplies a fresh recheck showing p1(x1)!=p1(x2) on the original pair. Proposed action: reject the trigger admission; accept or require an explicit certified normalization for the control. Strongest falsifier: if the host supplies a certified extensional equality D0_minus_{x1}=D0, d1=d0, and A1=A0 plus a fresh witness recheck on D0, then this trigger should be reclassified as the control; without that certificate, treating U as A or reusing the before receipt is a hidden rule change. The checked finite table from earlier findings concerns realized reports only and cannot license this admission beyond that finite scope.",
  "kind": [
    "counterexample",
    "repair"
  ],
  "next_attack": "Can the host produce an explicit normalization certificate showing that D0_minus_{x1}, d1, and A1 have exactly the original D0, d0, and A0 semantics and that a fresh recheck was performed on (x1,x2), or must it reject the trigger admission and treat the reused receipt as stale?",
  "statement": "An admission that claims OBSTRUCTION_REMOVED while deleting a domain case, changing the demand, weakening acceptance, erasing or relabeling an unavailable witness as demonstrated absence, or reusing a before receipt is not evidence of removing the original witnessed obstruction; within the stated scope, only fresh evidence on the preserved task, or a certified normalization plus fresh recheck, refutes that obstruction."
}