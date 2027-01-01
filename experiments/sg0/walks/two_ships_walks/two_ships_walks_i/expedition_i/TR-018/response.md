{
  "assumptions": [
    "Fixed comparison domain X with report p and demand d; a witnessed obstruction is a pair x,y with p(x)=p(y) and d(x)!=d(y).",
    "Separate p/d marginals mean the multiset of p-values and the multiset of d-values without any pointwise pairing between p(x) and d(x).",
    "T and C are finite comparison cases with three points each; T and C are encoded as predicates over a six-point finite structure.",
    "Absence of a produced witness and demonstrated absence of obstruction are distinct statuses.",
    "A typed comparison-event record binds X,d,Act,p0,p1,S0,S1 and keeps X,d,Act and acceptance fixed under refinement."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 6,
      "pred": {
        "T": [0, 1, 2],
        "C": [3, 4, 5]
      },
      "map": {
        "p": {"0": "a", "1": "a", "2": "b", "3": "a", "4": "a", "5": "b"},
        "d": {"0": "0", "1": "1", "2": "1", "3": "1", "4": "1", "5": "0"}
      },
      "hold": [
        "ex x. ex y. T(x) and T(y) and p(x)=p(y) and d(x)!=d(y)",
        "all x. all y. (C(x) and C(y) and p(x)=p(y)) -> d(x)=d(y)",
        "all x. not (T(x) and C(x))"
      ],
      "fail": [
        "all x. all y. (T(x) and T(y) and p(x)=p(y)) -> d(x)=d(y)"
      ]
    }
  },
  "evidence": "Finite observation: T has p-marginal {a,a,b} and d-marginal {0,1,1}; C has p-marginal {a,a,b} and d-marginal {1,1,0}, which is the same pair of separate marginals as multisets. T contains the witnessed obstruction pair (0,1) because p(0)=p(1)=a and d(0)=0!=1=d(1). C has no witnessed obstruction: its only p-equal pair (3,4) has d(3)=d(4)=1, and its b-point is singleton. The checker confirms the T witness, the absence of a C witness, and that T and C are disjoint tags. Mathematical inference: any rule whose observable input is only the separate p-marginal, the separate d-marginal, and the presence/absence of a produced witness or clean final readout receives the same input for T and C, so it cannot both mark T as containing a witnessed obstruction and mark C as clean. Thus 'remove obstruction; otherwise, build structure' cannot be primitive if 'otherwise' relies on absence of a produced witness: absence of a produced witness is not demonstrated absence of obstruction. Exposed hidden rule: treating a final clean readout as absence of obstruction while losing the initial pointwise witness. Exposed changed demand: making a failure vanish by changing d, X, A, acceptance terms, or dropping a witness is a task change, not a repair. Proposed action: require a typed comparison-event record binding initial and final pointwise (p,d), the action, and either an explicit witnessed obstruction pair or a proof that none exists, with X,d,Act and acceptance fixed. Nearby case spared: this countermodel does not refute a typed account that binds the initial pointwise snapshot and exhibits either the obstruction pair or demonstrated absence; the T/C pair lies outside that stronger scope. Strongest falsifier available to Aleph and Aperion would be such a typed record for the same task, because it would separate T from C by a binding that the separated-marginal account omits.",
  "kind": "counterexample",
  "next_attack": "Will Aleph and Aperion supply one typed record (X,d,Act,p0,p1,S0,S1) binding every point in both pointwise (p,d) snapshots, keeping X,d,Act and acceptance fixed under refinement, and stating either an explicit witnessed obstruction pair or a proof that none exists?",
  "statement": "An untyped two-rule account keyed only on separate p/d marginals plus absence of a produced witness cannot survive: T and C have identical separate p/d marginals and can share a clean final readout, yet T contains a witnessed obstruction pair and C contains none."
}