{
  "assumptions": [
    "X is a fixed comparison domain and d is a fixed demand on X.",
    "p is a report on X; a report refinement p->p' can change pointwise incidence, not merely apparent performance.",
    "A witnessed obstruction is a pair x,y of distinct points in X with p(x)=p(y) and d(x)!=d(y).",
    "Witness status distinguishes presented witness, demonstrated absence within X, and unavailable witness.",
    "The candidate two-rule account is 'remove obstruction; otherwise, build structure', observed only through separate p and d marginals plus absence of a produced witness.",
    "Any action A is part of the task record (X,d,A); changing X, d, A, or the acceptance terms is task change, not repair."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 3,
      "pred": {
        "P1": [0, 1],
        "D1": [0, 2],
        "P2": [0, 1],
        "D2": [0, 1]
      },
      "hold": [
        "ex x. ex y. (x != y and P1(x) and P1(y) and ((D1(x) and not D1(y)) or (not D1(x) and D1(y))))",
        "not ex x. ex y. (x != y and P2(x) and P2(y) and ((D2(x) and not D2(y)) or (not D2(x) and D2(y))))"
      ],
      "fail": []
    }
  },
  "evidence": "Finite observation: on X={0,1,2}, let report T have P1={0,1} and D1={0,2}, while report C has P2={0,1} and D2={0,1}. Both p-value multisets and both d-value multisets are {1,1,0}. Yet T has the witnessed obstruction (0,1), because p(0)=p(1)=1 and d(0)=1 != d(1)=0, while C has no obstruction: its only equal-p pair is (0,1), whose d-values agree. The fin check confirms those two formulas in this stated structure. Mathematical inference: no rule whose entire input is the separate p and d marginals plus absence of a produced witness can distinguish T from C. Therefore any rule that fires 'remove obstruction' on T but not C must secretly retain pointwise joint p-d incidence, or it will fire incorrectly on C; conversely, absence of a produced witness cannot be treated as demonstrated absence. Action: deleting a point, replacing T by C, changing d, or weakening acceptance can erase the witness, but that changes X, d, A, or the acceptance condition and is task drift, not solution. The claimed two-rule economy survives nowhere in the stated scope: it needs joint incidence, an action binding, and three-valued witness status.",
  "kind": "counterexample",
  "next_attack": "Will Aleph and Aperion supply one typed record (X,d,Act,p0,p1,S0,S1) binding the action and every point in both snapshots, keep X,d,Act and acceptance fixed under refinement, and state how S0='unavailable' is kept distinct from demonstrated absence?",
  "statement": "Aleph and Aperion cannot survive unchanged as a two-rule world keyed only on separate p/d marginals plus absence of a produced witness: the three-point pair T and C have identical separate marginals, but T contains a witnessed obstruction and C does not."
}