{
  "assumptions": [
    "X is the stated comparison domain for the original task.",
    "p:X→values is the report and d:X→values is the demand.",
    "A witnessed obstruction is a pair x,y∈X with p(x)=p(y) and d(x)≠d(y).",
    "Failure to produce a witness is unavailability unless an exhaustive search over the original X demonstrates absence.",
    "Removing a case changes X; changing d or the acceptance terms changes the original demand.",
    "A report refinement changes p and can eliminate a p-tie while also adding structure."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 3,
      "pred": {
        "P": 1,
        "D": 1
      },
      "hold": [
        "ex x. P(x)",
        "all x. all y. (P(x) and P(y) -> x = y)",
        "ex x. D(x)",
        "all x. all y. (D(x) and D(y) -> x = y)"
      ],
      "fail": [
        "ex x. ex y. ((P(x) <-> P(y)) and not (D(x) <-> D(y)))"
      ]
    }
  },
  "evidence": "Finite observation: let P encode p=1 and D encode d=1 on three points. The fin payload requires exactly one P-true and one D-true point. In model T they occur on different points; in model C they occur on the same point. The separate p and d value multisets are identical, and both can have 'no produced witness' if only the search output is observed, but T has a witnessed obstruction between the two P-false points because their D values differ, while C has none. Mathematical inference: pointwise joint p-d incidence on a fixed original X determines whether a witness exists; separate marginals or witness non-production do not. Demonstrated absence requires completeness over the original X; unavailability does not. Proposed action: on X={a,b}, p(a)=p(b)=0 and d(a)=0,d(b)=1, (a,b) is a witnessed obstruction. Refining p to p'(a)=0,p'(b)=1 kills the witness and adds a distinction, so one report refinement is simultaneously repair and build. Deleting b also kills the witness but changes X and loses the exact pair (a,b); setting d(b)=0 changes the demand; weakening acceptance discards the obstruction. A hidden rule is therefore required to fix which operation counts, whether removal must retain X and d, and what acceptance survives. Hence 'remove obstruction; otherwise, build structure' is not a disjoint two-rule decision keyed on separate p/d reports and produced-witness absence: 'otherwise' conflates demonstrated absence with unavailability, and deletion with repair. Any survival requires pointwise joint p-d incidence, an original-domain completeness status, and an invariant acceptance condition.",
  "kind": "counterexample",
  "next_attack": "When 'remove obstruction' fires, must X, d, and the acceptance terms remain fixed and must a complete search over the original X certify that no witness remains, or may deleting a case, refining p, or changing d count as success?",
  "statement": "Aleph and Aperion cannot survive unchanged as a two-rule world keyed only on separate p/d reports plus absence of a produced witness: a three-point pairing T has the same separate p and d value multisets as a witness-free pairing C yet contains a witnessed obstruction, and a single refinement or deletion can be repair, build, or task drift; survival requires retaining pointwise joint p-d incidence and an original-domain completeness/acceptance certificate."
}