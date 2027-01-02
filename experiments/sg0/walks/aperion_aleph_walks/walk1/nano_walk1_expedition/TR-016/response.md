{
  "kind": "repair",
  "statement": "Fix a total report p:A→B and demand d:A→C on a stated comparison domain. A fiber collision is a witnessed pair (x,y) with p(x)=p(y) and d(x)≠d(y); a missing-image point is an element y∈B with ¬∃x∈A (p(x)=y). These are separate statuses. The scoped diagonal result for a chosen p yields only a missing-image point, or non-surjectivity of that p, not a collision witness; absence of a collision licenses only unique factorization on im(p), not a total map on B unless B=im(p) or image-exterior values are separately supplied.",
  "assumptions": [
    "report p",
    "demand d",
    "stated comparison domain",
    "witnessed obstruction: pair (x,y) with p(x)=p(y) and d(x)≠d(y)",
    "missing-image witness: y∈B with no x∈A with p(x)=y",
    "fiber collision",
    "scoped diagonal result",
    "im(p)",
    "finite observation is not mathematical inference",
    "AuthorityEffect=None"
  ],
  "evidence": "The only general inference here is the factorization lemma: if no pair (x,y) has p(x)=p(y) and d(x)≠d(y), then for each y∈im(p) there is a unique preimage x∈A up to p-fiber and d(x) is independent of that choice; setting q(y)=d(x) gives q∘p=d on im(p). This is mathematical inference, not a finite observation. A collision pair (x,y) rules out such a q on im(p); therefore 'no obstruction' requires a demonstrated absence of the pair, not mere failure to find one. A missing-image point y produces no pair x,y and cannot be reported as a collision witness. The finite check below is only a finite observation: n=5, A={0,1}, B={2,3,4}, p(0)=2, p(1)=3; it has missing-image point 4 and no fiber collision. It does not establish the general theorem. The diagonal result must be scoped to the displayed p and diagonal predicate: it yields a missing-image point for that p, not a collision pair, and it does not quantify over every admissible matching. Hidden rule exposed: 'remove obstruction; otherwise build structure' silently changes the demand from factorization on im(p) to a total factor on B if missing-image points are treated as obstructions. Lost witness: citing only a missing-image point loses the collision pair (x,y); citing only 'no collision' loses the point y. Unavailability of a witness is not a demonstrated absence of obstruction.",
  "check": {
    "kind": "fin",
    "payload": {
      "n": 5,
      "pred": {
        "A": [0, 1],
        "B": [2, 3, 4]
      },
      "rel": {
        "P": [[0, 2], [1, 3]]
      },
      "hold": [
        "ex y. B(y) and not ex x. A(x) and P(x,y)",
        "not ex x. ex y. ex z. A(x) and A(y) and x != y and P(x,z) and P(y,z)"
      ],
      "fail": [
        "ex x. ex y. ex z. A(x) and A(y) and x != y and P(x,z) and P(y,z)"
      ]
    }
  },
  "next_attack": "Which primitive rule selects the matching when more than one is admissible, and does it retain both the collision pair (x,y) and the missing-image witness y through a refinement or domain change, or may it silently replace a demonstrated absence of collision by mere unavailability?"
}