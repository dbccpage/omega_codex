{
  "assumptions": [
    "Fix a carrier set X and, where present, total maps p: X -> reports and d: X -> demands.",
    "A witnessed obstruction is an ordered pair (x,y) in X^2 with p(x)=p(y) and d(x)!=d(y).",
    "no-carrier: X is empty.",
    "no-evaluator: p or d is undefined.",
    "renaming: a bijective relabeling of presentation names; a contraction or identification is not a renaming.",
    "presentation change: any change to names, cases, demand d, or acceptance terms."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 1,
      "pred": {
        "C": [],
        "E": [],
        "W": []
      },
      "hold": [
        "all x. not C(x)",
        "all x. not E(x)",
        "all x. not W(x)"
      ],
      "fail": [
        "ex x. C(x)",
        "ex x. E(x)",
        "ex x. W(x)"
      ]
    }
  },
  "evidence": "Finite observation: this finite model has empty C, E, and W, so there is no carrier element, no evaluator element, and no witness object; it is not a table row witnessing p(x)=p(y) and d(x)!=d(y). Mathematical inference: from no witness pair one cannot infer witnessed nullity. Under no-carrier, existential witness statements are empty; under no-evaluator, d(x)!=d(y) is not evaluable at all. A changed demand d' with d'(x)=d'(y), or a lost witness from removing the carrier/evaluator, also makes the pair vanish without solving the original task. Renaming: a bijective renaming preserves the empty model and, for a genuine pair, preserves the obstruction; a non-bijective contraction that merges x and y can erase the pair, but that is presentation contraction, not renaming invariance. Action: do not branch to 'no obstruction' or 'build structure' from the witnessless table; mark status as unavailable/no-evaluator and require an audit record retaining original X, p, d, x, y, and the presentation map. Nearby case to spare: a nonempty carrier with total p,d and an explicit pair x,y satisfying p(x)=p(y), d(x)!=d(y) is a genuine obstruction and is not attacked here.",
  "kind": "counterexample",
  "next_attack": "When the audit record says the pair disappeared, does it retain the original X, p, d, both witnesses x,y, and the exact renaming/contraction map, and does it mark the status unavailable rather than null?",
  "statement": "The witnessed pair alone is not a sufficient primitive calculus: the no-carrier/no-evaluator finite model has zero witnessed pairs, so the same formal output is produced by unavailability and by witnessed nullity; without an explicit status and audit record, the candidate cannot decide the branch."
}