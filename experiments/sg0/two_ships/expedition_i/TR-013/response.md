{
  "assumptions": [
    "X is a finite comparison domain fixed across the intervention history.",
    "p:X→P is the report map and d:X→D is the demand map.",
    "A witnessed obstruction is an ordered pair (x,y) in X×X with p(x)=p(y) and d(x)≠d(y).",
    "'Remove obstruction; otherwise, build structure' is read in priority order: repair applies when an initial witness exists; build applies only when none exists.",
    "Deleting a point, changing d, or weakening acceptance terms is not repair of the original task.",
    "Absence of obstruction is accepted only after complete search over the fixed X; an unavailable witness is a different status.",
    "The accepted intervention record binds initial and final pointwise (p,d), the action, and any witness on the same domain.",
    "This pass treats 'replacement of witnessed difference' as replacing the decision input by that complete record, not as replacing the definition of witnessed obstruction."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "rel": {
        "SameP0": [[0,0],[0,1],[1,0],[1,1]],
        "DiffD0": [[0,1],[1,0]],
        "SameP1": [[0,0],[1,1]],
        "DiffD1": [[0,1],[1,0]]
      },
      "hold": [
        "ex x. ex y. (SameP0(x,y) and DiffD0(x,y))",
        "ex x. ex y. (SameP0(x,y) and DiffD0(x,y) and not SameP1(x,y))",
        "all x. all y. not (SameP1(x,y) and DiffD1(x,y))",
        "all x. all y. (DiffD0(x,y) <-> DiffD1(x,y))"
      ],
      "fail": [
        "ex x. ex y. (SameP1(x,y) and DiffD1(x,y))"
      ]
    }
  },
  "evidence": "Finite observation: the checked two-point model has initial p(0)=p(1) and d(0)≠d(1), so (0,1) is a witnessed obstruction; finally p'(0)≠p'(1) with d unchanged, so no witness remains. The domain remains {0,1} and the demand is unchanged. The same action also splits the initial p-class, so it both repairs and builds. Mathematical inference: priority still classifies this as a repair; the additional building is a byproduct, not a second firing or an ambiguity. The prior objection that it is 'not a genuine separation' therefore imports an unstated exclusive-partition demand, whereas the stated rule only says 'otherwise.' Lost witness: comparing only the clean final readout would lose (0,1); the fixed-domain initial snapshot retains it. Finite observation must not be inflated into a general impossibility result here; the universal claim needs the exclusive demand, not this model. Proposed action: accept survival only with (i) fixed X, (ii) complete initial/final joint (p,d), action and explicit witness, and (iii) priority semantics; refuse records that remove points, alter d, weaken acceptance, or substitute failure-to-witness for demonstrated absence.",
  "kind": "counterexample",
  "next_attack": "When you say 'two-rule world', do you mean priority—repair fires whenever the initial fixed-domain witness exists even if the same action also builds—or an exclusive partition in which one rule must be uniquely identifiable, and if the latter, where is that requirement stated?",
  "statement": "The prior no-survival conclusion overreaches: a fixed-domain action can both remove an initial witnessed obstruction and build distinctions and still be an unambiguous repair under 'remove obstruction; otherwise build,' so survival is refuted only if an unstated exclusive-separation requirement is added; under priority semantics the necessary condition is the complete fixed-domain initial/final joint record, action, and witness status, not mutual exclusion."
}