{
  "assumptions": [
    "Finite comparison domain X with report p:X->V and demand d:X->W.",
    "A witnessed obstruction is a pair x,y in X with p(x)=p(y) and d(x)!=d(y).",
    "Final clean means absence of a witnessed obstruction under the final demand only.",
    "Demand replacement is a change d0->d1; it is not, by itself, removal of a d0-obstruction.",
    "Repair preserves the task's demand identity and removes the original witnessed obstruction; build structure increases report distinctions.",
    "Unavailable initial pointwise (p0,d0) and demonstrated absence of obstruction are different statuses."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "map": {
        "p0": [0, 0],
        "p1": [0, 0],
        "d0": [0, 1],
        "d1": [0, 0]
      },
      "hold": [
        "ex x. ex y. (p0(x) = p0(y) and d0(x) != d0(y))",
        "all x. all y. not (p1(x) = p1(y) and d1(x) != d1(y))",
        "all x. p1(x) = p0(x)",
        "ex x. d1(x) != d0(x)",
        "all x. all y. d1(x) = d1(y)"
      ],
      "fail": [
        "ex x. ex y. (p1(x) = p1(y) and d1(x) != d1(y))",
        "all x. d1(x) = d0(x)"
      ]
    }
  },
  "evidence": "Finite observation: in the n=2 model the initial record has a witnessed obstruction under d0 and the final record is clean under d1, yet the report is pointwise unchanged and d1 has been made constant. Mathematical inference: literal 'remove obstruction' cannot distinguish this demand retreat from repair because the obstruction vanished by changing the task demand, not by removing its cause in p; final cleanliness certifies absence only under d1, not under d0. Proposed action and conservation obligation: reject any repair claim unless the same finite X, demand identity, trusted initial (p0,d0), final (p1,d1), action, and original witness or an explicitly certified absence are retained; an unavailable witness must not be recorded as no obstruction. Scope: mutable demand or final-clean-only acceptance. Nearby spared case: d1 is the same demand as d0, initial obstruction is witnessed, and p1 separates the obstructed pair, or the task explicitly declares replacement of d as its objective.",
  "kind": "counterexample",
  "next_attack": "Will Aleph and Aperion supply one typed record binding the same finite X, demand identity, trusted initial (p0,d0), final (p1,d1), and action, and state whether changing d is illegal or an explicitly new task, or else concede that a clean final readout cannot distinguish repair from demand retreat?",
  "statement": "A two-rule 'remove obstruction; otherwise build structure' account does not survive demand replacement as an account of repair: a demand-constantizing action produces a final-clean record with p unchanged, so the first rule labels demand retreat as repair; survival is possible only in the narrower scope where demand identity is explicitly immutable and trusted initial/final pointwise records plus the action are bound, while the nearby case of a disclosed task-level demand replacement must be spared."
}