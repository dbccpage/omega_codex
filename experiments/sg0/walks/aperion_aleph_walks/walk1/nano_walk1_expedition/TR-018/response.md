{
  "assumptions": [
    "Scope is the finite checker model n=3 only: A=B=C={0,1,2}, with B fixed independently of range(p); p=[0,0,1] and d=[0,1,0].",
    "An obstruction witness is a pair (x,y) with p(x)=p(y) and d(x)!=d(y); a missing-image point is y_B in B with no x satisfying p(x)=y_B.",
    "A build is a typed map g:B->C with g o p = d, so B is the shared middle. Deleting cases, changing d, refining p, or replacing B is a changed input rather than a factor of the original (p,d).",
    "AuthorityEffect=None; the model is only finite evidence and does not establish a global impossibility beyond the stated conditions."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 3,
      "rel": {},
      "pred": {},
      "map": {
        "p": [0, 0, 1],
        "d": [0, 1, 0]
      },
      "const": {},
      "hold": [
        "ex x. ex y. (p(x) = p(y) and d(x) != d(y))",
        "ex y. all x. (p(x) != y)"
      ],
      "fail": [
        "all x. all y. (p(x) = p(y) -> d(x) = d(y))"
      ]
    }
  },
  "statement": "On this fixed-B finite instance, 'remove obstruction; otherwise build' is not a closed typed operation preserving the original input: obstruction removal cannot simultaneously keep the original p, d, B, both witness coordinates, and the obstruction status, while a no-obstruction branch does not determine the factor on a missing-image point without an explicit selection rule.",
  "evidence": "Finite observation: the checked structure has an obstruction witness at (0,1), since p(0)=p(1)=0 and d(0)=0!=1=d(1), and it has a missing-image point y=2, since range(p)={0,1}. Mathematical inference: no g:B->C satisfies g o p=d, because g(0)=d(0)=0 and g(0)=d(1)=1. Proposed action: deleting coordinate 1 loses the witness (0,1); editing d(1) to 0 changes the demand; refining p to separate 0 and 1 destroys the original equality p(0)=p(1) and changes the report; replacing B with range(p) removes the missing-image point and hides the fixed-B padding distinction. After any such obstruction-free edit, g(2) remains unconstrained and is non-unique because the demand codomain has more than one available value; choosing g(2) requires a hidden rule or an explicit continuation selection. Thus an escape from this instance can retain only a proper part of (original p, original d, fixed B, witness pair, missing-image witness), not all of them.",
  "next_attack": "Which primitive, if any, preserves the original collision witness (x,y) as a labeled observation when p is refined, retains the missing-image witness y_B, and explicitly marks the refinement as a changed report rather than a factor of the original demand?",
  "kind": "counterexample"
}