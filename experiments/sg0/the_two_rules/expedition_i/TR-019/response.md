{
  "statement": "Aleph and Aperion cannot survive arbitrary replacement of a witnessed difference under a two-rule 'remove obstruction; otherwise build' account: a total demand-preserving report replacement p'=d and a total demand change D->E both give a W-empty readout, so the account needs an explicit typed version/task-preservation guard in the shared middle; a same-before/same-mapping antibody or a Symbol Game string label adds no unique observation.",
  "assumptions": [
    "Finite comparison domain X with report p and demand d, where the witnessed obstruction is W(p,d) = {(x,y): x!=y, p(x)=p(y), d(x)!=d(y)}.",
    "Total maps versus unavailability U versus demonstrated absence A: U is not invoked when p and d are total.",
    "Two-rule reading: if W is nonempty remove/repair the obstruction; otherwise build structure.",
    "Operadic composition uses a typed shared middle carrying the comparison record and its version or term identity, not only a status string.",
    "Antibody control rewrites are compared only when before and mapping are the same.",
    "R1/R2 are considered under the finite replacement scope of the prior findings, not as universal claims."
  ],
  "evidence": "Finite observation: on X={0,1}, let original p be constant (P={0,1}), demand d distinguish the points (D={0}), let Q={0} encode p'=d, and let E={0,1} encode the changed constant demand. The checker model holds: original witness (0,1) exists; under (Q,D), with demand preserved, W is empty; under (P,E), with demand changed, W is empty. Both replacements are total, so unavailability never occurs and a U status cannot separate them. Mathematical inference: W-empty alone has no unique meaning; it is compatible with a report replacement that preserves d and with a demand change that discards the original task. This confirms Step 17 and limits Step 18: W/A sufficiency applies only to the total unchanged-comparison scope. It also explains Step 11: noncommutation is controlled by hidden witness-availability/retargeting and term version, not by two primitive rules. Proposed action: the minimal interface keeps a typed shared middle (X,p,d,version) with W nonempty -> repair, total W empty and version/task unchanged -> build, non-total or version mismatch -> reject/quarantine before composition. p'=d is admissible only while d and the task identity are preserved; D->E is not silently admissible. Discard any Symbol Game string-only readout, and discard an antibody that compares only the same before and mapping because both records above present the same W-empty abstraction; retain an antibody only if it observes p/d version change. Operadic composition is the one component with a unique prediction: it rejects a graft when the shared middle's typed record or version does not match.",
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "pred": {
        "P": ["0", "1"],
        "D": ["0"],
        "Q": ["0"],
        "E": ["0", "1"]
      },
      "hold": [
        "all x. P(x)",
        "all x. (Q(x) <-> D(x))",
        "all x. E(x)",
        "ex x. ex y. x != y and P(x) and P(y) and ((D(x) and not D(y)) or (not D(x) and D(y)))",
        "all x. all y. not (x != y and (Q(x) <-> Q(y)) and ((D(x) and not D(y)) or (not D(x) and D(y))))",
        "all x. all y. not (x != y and P(x) and P(y) and ((E(x) and not E(y)) or (not E(x) and E(y))))"
      ]
    }
  },
  "kind": [
    "counterexample",
    "repair"
  ],
  "next_attack": "When the shared middle is only a W-empty string and both Q=d and E produce total W-empty records, which explicit field and finite check in the typed middle rejects an unauthorized demand change before the otherwise-build rule fires?"
}