{
  "assumptions": [
    "Fixed comparison domain Q with report p and demand d; P(x,y) iff p(x)=p(y), D(x,y) iff d(x)=d(y).",
    "W(x,y) := x != y and P(x,y) and not D(x,y): a witnessed obstruction.",
    "Ext(x,y): a licensed extension edge in the current finite closure search.",
    "W-status: W = witnessed obstruction present; A = checked no-W certificate on the current domain; U = unresolved/unavailable witness or capacity exhaustion.",
    "Closure: no Ext successor from the current state.",
    "R2: the proposed 'otherwise build' action.",
    "Finite observation: truth in the n=4 structure; mathematical inference: a universal implication; proposed action: firing R2."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 4,
      "rel": {
        "P": [[1,1],[1,2],[2,1],[2,2]],
        "D": [[1,1],[2,2]],
        "Ext": [[3,3]]
      },
      "hold": [
        "ex x. ((not (ex y. Ext(x,y))) and (ex z. x != z and P(x,z) and not D(x,z)))",
        "ex x. ex z. x != z and P(x,z) and not D(x,z)"
      ],
      "fail": [
        "not (ex x. ex y. Ext(x,y))",
        "ex x. ex z. (x != z and P(x,z) and not D(x,z) and (ex y. Ext(x,y)))"
      ]
    }
  },
  "evidence": "Finite observation: in this n=4 structure, state 1 has no Ext successor, while (1,2) satisfies x != z, P(x,z), and not D(x,z). Thus the state is Ext-closed yet carries a witnessed obstruction W. The Ext edge at 3->3 makes the global 'no Ext anywhere' formula false, and the last fail formula confirms that no W-bearing state in this model has an Ext successor. Mathematical inference: this refutes the universal claim 'no Ext successor implies proved absence of W and therefore licenses R2'. It is one finite countermodel; the inference that closure is never sufficient would require holding the same P, D, domain, and capacity across all states. Proposed action: R2 'otherwise build' is not licensed here, because W is present and there is no A certificate; capacity exhaustion U is likewise not A. Changing D to make D(1,2) true, or deleting the pair 1,2, would make W vanish, but that is a changed demand/domain or lost witness, not a proof that the original obstruction was absent. The hidden rule is the step from non-extendability to A or to R2; the closure primitive must carry typed W-status and current domain/p,d/capacity, with R2 permitted only from A on the unchanged domain.",
  "kind": "counterexample",
  "next_attack": "Which single typed primitive, if any, carries both no Ext from the current state and a no-witness certificate over the current domain while keeping W, A, and U distinct, and what rule prevents a domain/demand change from counting as A?",
  "statement": "A bare closure/exhaustion witness (no Ext successor) is insufficient to license R2 'otherwise build' because it is compatible with a surviving witnessed obstruction W, so the least sufficient primitive must keep W, A, and U distinct and permit R2 only from proved A-status on the unchanged domain, report, and demand."
}