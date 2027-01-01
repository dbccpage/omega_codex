{
  "assumptions": [
    "Finite comparison domain X={0,...,5}; T and C are compared subdomains.",
    "Report p and demand d take two values in this finite witness, encoded by unary predicates POne and DOne.",
    "A witnessed obstruction is a pair x,y with p(x)=p(y) and d(x)!=d(y).",
    "W(x) means point x appears in a produced-witness report; an empty W means no witness was produced.",
    "Marginals are counts of p and d values inside T or C; joint incidence is the point-level pairing (p(x),d(x)).",
    "Unavailability is failure to produce a witness on the current domain; demonstrated absence requires search-completeness over the original X.",
    "Acceptance terms decide whether no produced witness counts as success."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 6,
      "pred": {
        "T": [0, 1, 2],
        "C": [3, 4, 5],
        "POne": [0, 3],
        "DOne": [1, 3],
        "W": []
      },
      "hold": [
        "all x. (T(x) or C(x)) and not (T(x) and C(x)).",
        "ex x. T(x) and POne(x).",
        "ex x. T(x) and DOne(x).",
        "ex x. C(x) and POne(x).",
        "ex x. C(x) and DOne(x).",
        "all x. all y. (T(x) and T(y) and POne(x) and POne(y)) -> x = y.",
        "all x. all y. (T(x) and T(y) and DOne(x) and DOne(y)) -> x = y.",
        "all x. all y. (C(x) and C(y) and POne(x) and POne(y)) -> x = y.",
        "all x. all y. (C(x) and C(y) and DOne(x) and DOne(y)) -> x = y.",
        "ex x. ex y. T(x) and T(y) and (POne(x) <-> POne(y)) and not (DOne(x) <-> DOne(y)).",
        "all x. all y. (C(x) and C(y) and (POne(x) <-> POne(y))) -> (DOne(x) <-> DOne(y)).",
        "all x. not W(x)."
      ],
      "fail": [
        "all x. all y. (T(x) and T(y) and (POne(x) <-> POne(y))) -> (DOne(x) <-> DOne(y))."
      ]
    }
  },
  "evidence": "Finite observation for this X only: T={0,1,2} and C={3,4,5}; POne={0,3}, DOne={1,3}, and W is empty. T and C therefore have identical binary p- and d-marginals (one true p-point and one true d-point each) and both report no produced witness. Yet T contains the witnessed obstruction (1,2): both have p=0 while d(1)=1 and d(2)=0. C has p=d at point 3 and (0,0) at points 4 and 5, so C has no p-equal, d-different pair. Mathematical inference within that scope: any rule receiving only the univariate marginals and the produced-witness report gets the same typed input on T and C but must return different obstruction statuses; such a rule is unsound or incomplete over the original domain. The lost observation is the point-level joint incidence: collapsing to counts erases the pair (1,2), the only thing distinguishing T from C. The missing shared middle term is original-domain joint (p,d) incidence together with search-completeness status. Proposed action attack: 'remove obstruction; otherwise build' changes X when a case is deleted, so non-detection afterward is unavailability on a reduced domain, not demonstrated absence on the original X; refining p can simultaneously repair and build and so is not a clean second primitive rule. Treating reduced-domain non-detection as 'otherwise build' is a hidden acceptance-rule change and loses the exact witness. Scope caveat: this finite counterexample refutes only the flat two-rule world keyed on marginals and produced-witness reports; it does not refute richer rules that retain joint incidence or a complete original-domain certificate. Aleph and Aperion can survive only by paying that extra retained term, which abandons the stated two-rule world.",
  "kind": "counterexample",
  "next_attack": "Will Aleph and Aperion name and publish the typed shared middle term—point-level joint p–d incidence plus an original-domain search-completeness status—or exhibit a rule that distinguishes T from C while taking only p/d marginals and the produced-witness report?",
  "statement": "Aleph and Aperion cannot survive as a two-rule world keyed only on p/d marginals and produced-witness reports: on the stated six-point domain, T and C have identical marginals and no produced witness, while T has a witnessed obstruction and C does not; any repair must retain joint p–d incidence or an original-domain completeness certificate."
}