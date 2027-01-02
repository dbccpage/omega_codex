{
  "assumptions": [
    "AuthorityEffect=None",
    "X is a comparison domain; p:X→P is a report map and d:X→D is a demand map",
    "R(x,y) := (p(x)=p(y)); D(x,y) := (d(x)=d(y)); witnessed obstruction O(x,y) := R(x,y) ∧ ¬D(x,y)",
    "finite-model witness: X={0,1}, p constant so R is universal, d separates 0 and 1 so D is diagonal",
    "proposed action 'remove obstruction; otherwise build structure' is not typed until it specifies whether the output is a restricted X, a refined p, or a changed d",
    "shared middle terms: report-equality class [x]_p and demand-equality class [x]_d; a lost observation is the pair (0,1)"
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "rel": {
        "R": [[0,0],[0,1],[1,0],[1,1]],
        "D": [[0,0],[1,1]]
      },
      "hold": [
        "ex x. ex y. R(x,y) and not D(x,y)"
      ],
      "fail": [
        "all x. all y. R(x,y) -> D(x,y)"
      ]
    }
  },
  "evidence": "In the two-point model, (0,1) is a witnessed obstruction: p(0)=p(1) and d(0)≠d(1). A finite observation restricted to {0} after deleting 1 contains no obstruction; refining p to separate 0 and 1 also removes it. These are different typed outputs: one deletes an observed case and the original witness, the other changes the report. Both satisfy the bare 'no obstruction' test, so that test cannot distinguish a repair of the original task from a weakened or altered task. The mathematical no-obstruction claim 'all x,y R(x,y)→D(x,y)' fails here; its failure is an existential witness, not a license to infer the 'otherwise' branch from an unobserved absence. The hidden rule is a domain change or report refinement disguised as removal; the lost middle term is the witness pair (0,1) and its report/demand classes.",
  "kind": "counterexample",
  "next_attack": "Does the action require retaining the witness pair (x,y) and its [x]_p and [x]_d classes along the continuation, and which primitive quantifier separates an exhausted no-obstruction check from an unobserved witness under a selected matching?",
  "statement": "The rule 'remove obstruction; otherwise build structure' is not thereby a two-rule primitive calculus: for fixed p and d, a refinement or case deletion can make the same no-obstruction predicate true while changing the comparison domain or report, so the predicate licenses the 'otherwise build' branch only after an explicit domain, selection quantifier, and witness-retention condition are fixed."
}