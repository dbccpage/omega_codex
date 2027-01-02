{
  "assumptions": [
    "Local presentations A and B have no shared names or universal carrier: P is the report p on A and Q is the demand d on B; A and B are only indices in a finite observation.",
    "A bijection from A to B is admissible when no cross-local preservation rule has been declared; assuming P must correspond to Q would be an implicit correspondence.",
    "Relative to a matching M, a witnessed obstruction is a pair x,y in the comparison domain with p(x)=p(y) and d(M(x))!=d(M(y)).",
    "Demonstrated absence is universal over all pairs for a fixed matching; unavailability is failure to produce a witness under an unspecified or unfixed matching; they are different statuses.",
    "Changing the matching is a presentation change; it is not a report refinement and does not prove that an obstruction was removed from the demand."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 6,
      "pred": {
        "A": [0, 1, 2],
        "B": [3, 4, 5],
        "P": [0, 1],
        "Q": [5]
      },
      "rel": {
        "R": [[0, 3], [1, 4], [2, 5]],
        "S": [[0, 3], [1, 5], [2, 4]]
      },
      "hold": [
        "all x. A(x) or B(x)",
        "all x. not (A(x) and B(x))",
        "all x. A(x) -> ex y. R(x,y)",
        "all x. A(x) -> ex y. S(x,y)",
        "all y. B(y) -> ex x. R(x,y)",
        "all y. B(y) -> ex x. S(x,y)",
        "all x. all y. (R(x,y) -> (A(x) and B(y)))",
        "all x. all y. (S(x,y) -> (A(x) and B(y)))",
        "all x. all y. all z. (R(x,y) and R(x,z) -> y=z)",
        "all x. all y. all z. (S(x,y) and S(x,z) -> y=z)",
        "all x. all y. all z. (R(x,y) and R(z,y) -> x=z)",
        "all x. all y. all z. (S(x,y) and S(z,y) -> x=z)",
        "ex x. ex y. ex z. (R(x,y) and S(x,z) and y != z)",
        "all x. all y. all u. all v. (A(x) and A(y) and R(x,u) and R(y,v) and (P(x) <-> P(y)) -> (Q(u) <-> Q(v)))",
        "ex x. ex y. ex u. ex v. (A(x) and A(y) and S(x,u) and S(y,v) and (P(x) <-> P(y)) and not (Q(u) <-> Q(v)))"
      ],
      "fail": [
        "all x. all y. all u. all v. (A(x) and A(y) and S(x,u) and S(y,v) and (P(x) <-> P(y)) -> (Q(u) <-> Q(v)))"
      ]
    }
  },
  "evidence": "Finite observation: the six-point structure contains two local presentations A={0,1,2} and B={3,4,5}. Report P groups 0 and 1 together; demand Q is false at 3,4 and true at 5. R and S are both bijections A->B and both are admissible under the declared criterion, which contains no shared names, global identity, or cross-sort preservation rule. Under R, 0 and 1 go to 3 and 4, so equal report values receive equal demand values across every pair: no obstruction. Under S, 0 and 1 go to 3 and 5, so the pair witnesses p(0)=p(1) while d(S(0))!=d(S(1)): a witnessed obstruction. R and S differ only at the matching, and the extension of Q did not change. Mathematical inference: without a selection rule, the verdict is not invariant. R erases the witness by presentation change rather than by report refinement, removal of a case, or changed demand; calling its result demonstrated absence silently quantifies over R alone, while treating S's witness as global silently chooses S. If neither matching is selected, the correct status is unavailability/undetermined, not absence. Proposed action: do not apply 'remove obstruction; otherwise build structure' to these presentations until a matching policy is declared; record the R-relative and S-relative verdicts separately. Hidden rules exposed are canonical choice of one bijection, identification of P with Q, or weakening acceptance so that absence under one matching counts as global absence. Scope: equal-cardinality local presentations with no declared correspondence where admissible matchings send one equal-report class both to a uniform demand class and to a mixed demand class. Nearby case spared: if correspondence is explicitly declared, or every admissible matching gives the same demand value on each report class, the obstruction verdict is invariant and this counterexample does not apply.",
  "kind": "counterexample",
  "next_attack": "Does the calculus require obstruction to hold for every admissible matching or only for one selected matching, and if the latter, which primitive rule selects it without retroactively turning R's lost witness into demonstrated absence?",
  "statement": "With shared names, a global carrier, and implicit correspondence removed, two equally admissible bijections between the same local presentations can yield unequal obstruction verdicts, so 'remove obstruction; otherwise build structure' is under-specified until matching selection and verdict status are made primitive."
}