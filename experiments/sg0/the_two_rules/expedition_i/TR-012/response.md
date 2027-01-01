{
  "assumptions": [
    "Fix a stated comparison domain, a report p, and a demand d.",
    "A witnessed obstruction is a pair x,y with p(x)=p(y) and d(x)≠d(y).",
    "A finite observation records only hosted witnesses and hosted statuses; failure to exhibit a witness does not by itself certify absence of obstruction.",
    "Unavailable witness and demonstrated absence are distinct statuses even when both appear as no hosted witness.",
    "Changing the demand, deleting a case, or weakening acceptance terms changes the task and cannot count as solving the original task.",
    "The proposed quotient retains only distinctions available to host and models."
  ],
  "check": null,
  "evidence": "Finite observation: a trace can contain no pair satisfying p(x)=p(y) and d(x)≠d(y), or contain a pair that later ceases to satisfy equality after a report refinement; both may look identical at the quotient boundary. Mathematical inference: from no exhibited pair one cannot infer demonstrated absence obstruction unless a boundedness or coverage certificate is supplied. Therefore 'otherwise, build' is a rule over a union of at least two statuses—unavailable witness and certified absence—unless the quotient explicitly records that certificate. If it does record it, the certificate and its coverage rule are an additional primitive beyond the two claimed rules. If it does not, two histories with identical host/model-observable quotient can require different actions, so the quotient is not sufficient. Proposed action: do not replace the story on a witnessed-difference quotient alone; require a demand-preserving transition account that records witness/status provenance and retargeting. Strongest rival: a three-status account—(i) witnessed obstruction, (ii) witness unavailable, (iii) certified absence—with explicit demand preservation, bounded coverage certification, and deterministic retargeting or refusal when a named pair stops satisfying p(x)=p(y). Under that rival, 'remove obstruction; otherwise, build' is not two primitive rules but a compressed decision over these statuses. A changed demand or deleted case can make a failure vanish, which is a task change, not removal; a lost witness without retargeting is not absence; and the choice between refusal, retargeting, and building on unavailable witness is a hidden rule. The falsifier against the quotient-only account is any pair of finite histories that agree on every retained p,d distinction but differ in this decision; the quotient must then either admit an extra status/rule or fail to explain the action.",
  "kind": [
    "counterexample",
    "conjecture"
  ],
  "next_attack": "Provide a host/model-observable certificate that distinguishes unavailable witness from demonstrated absence and fixes the action when p(x)=p(y) ceases to hold, without adding a third rule or changing the demand; if no such certificate exists, how can the observational quotient be tested before 'otherwise, build' silently changes the task?",
  "statement": "The observational quotient does not preserve a two-rule Aleph/Aperion account: at most it preserves witnessed obstruction versus no hosted witness, but the latter conflates unavailable witness with demonstrated absence and therefore hides a certification/retargeting rule. No verdict of 'two primitive rules' survives unless that third status and rule are explicitly added."
}