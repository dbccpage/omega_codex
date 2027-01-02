{
  "assumptions": [
    "fixed report p on a stated comparison domain",
    "fixed demand d on the same stated comparison domain",
    "witnessed obstruction: a pair x,y with p(x)=p(y) and d(x)!=d(y)",
    "report refinement r",
    "coherence and no-join fork obstruction are assessed under the original p and d unless an explicit change of demand is recorded",
    "unavailability of a witness is distinct from demonstrated absence of obstruction",
    "finite two-element comparison domain with maps p, d, and r"
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "map": {
        "p": [0, 0],
        "d": [0, 1],
        "r": [0, 0]
      },
      "hold": [
        "ex x. ex y. (p(x)=p(y) and d(x)!=d(y) and r(x)=r(y))"
      ]
    }
  },
  "evidence": "Finite observation: the two-element model satisfies the displayed formula, so there is a witnessed pair x,y with equal p, unequal original d, and equal refined demand r. Mathematical inference: r erases the original d-distinction on that pair; the original obstruction witness is not removed from the original comparison domain, and r supplies no join or receipt for it. Therefore the refinement removes the visible failure only by changing the demand or dropping the witness. Proposed action: classify that operation as obstruction loss, not coherence progress; accept a dissolution claim only if the fixed p,d are retained and the record contains either the handled witness with a typed receipt or an exhaustive no-witness/rejection certificate. Availability of no certificate is not a proof of absence.",
  "kind": "counterexample",
  "next_attack": "For one fixed p,d and one recorded refinement r, where is the machine-readable common-domain table together with either the retained witness (x,y with p(x)=p(y) and d(x)!=d(y)) and its receipt or an exhaustive certificate that no such witness exists under the unchanged original demand?",
  "statement": "On a fixed report p and demand d, coherence counts as progress only when the refinement preserves d on the compared records and retains either the original obstruction witness plus a machine-readable receipt or an exhaustive rejection certificate; a refinement that makes the d-difference vanish is loss of the witness, not dissolution of the no-join fork obstruction."
}