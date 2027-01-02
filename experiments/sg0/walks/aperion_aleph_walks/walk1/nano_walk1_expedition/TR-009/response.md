{
  "assumptions": [
    "Fix a stated comparison domain, report p, demand d, and acceptance version c.",
    "A witnessed obstruction is a distinct pair (x,y) with p(x)=p(y) and d(x)!=d(y).",
    "A presentation change h is alignment information only where its images are explicitly carried and paid in the record.",
    "Unavailability of a witness (U) is not demonstrated absence of obstruction (N); N requires an exhausted finite scan under a recorded c.",
    "A report refinement may both remove an obstruction and add structure, so 'remove obstruction; otherwise build' is not by itself a complete rule system."
  ],
  "check": {
    "kind": "all",
    "payload": {
      "n": 3,
      "pred": ["P", "D"],
      "map": ["f"],
      "hyp": [
        "all x. P(x) <-> P(f(x))",
        "all x. D(x) <-> D(f(x))"
      ],
      "goal": "all x. all y. (((P(x) <-> P(y)) and not (D(x) <-> D(y))) -> ((P(f(x)) <-> P(f(y))) and not (D(f(x)) <-> D(f(y)))))"
    }
  },
  "evidence": "Finite observation: on a two-point domain, P(0)=P(1)=1 and D(0)!=D(1) is already a non-vacuous obstruction witness. The prior Step 8 finite check was refused for exceeding the formula limit, so it is data to review, not a checked countermodel. Mathematical inference: the checker records the elementary invariance that pointwise preservation of P and D under an alignment f preserves both equality of report readouts and inequality of demand readouts. Hence a pair cannot become resolved while f remains demand-preserving and c fixed; a purported twin flip must hide a changed demand, changed acceptance version, or non-pointwise readout. Proposed action: carry (c, {x,y}, h(x), h(y), sigma), where sigma is O (witnessed obstruction), N (exhausted scan showing absence under c), or U (witness unavailable). Only the two tracked elements need explicit images for a single pair; full-domain matching is an unnecessary payment. If h changes d, record that as a separate demand-change token. Nontrivial adequacy requires x!=y, p(x)=p(y), d(x)!=d(y) for O; a vacuous or singleton domain yields U, never N.",
  "next_attack": "Can you exhibit a finite <=3-element model in which two alignments preserve c, p, and d on both tracked points yet assign the tracked pair different obstruction statuses? If not, retract the Step 8 demand-preserving twin-flip and state whether a hidden demand change or acceptance-version change was being smuggled in.",
  "statement": "The minimal sufficient paid record is (c, {x,y}, h(x), h(y), sigma) with sigma three-valued and h required only on the tracked witness points; a demand-preserving twin flip is impossible, while demanding a whole-domain element matching overpays and does not repair a hidden change of demand or acceptance version.",
  "kind": "repair"
}