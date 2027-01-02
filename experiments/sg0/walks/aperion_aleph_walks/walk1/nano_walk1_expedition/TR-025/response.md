{
  "assumptions": [
    "carrier universe C={0,1,2,3}",
    "demand family D={d0,d1}",
    "legal state maps P={p0,p1,p2,p3} on C",
    "shared context c=7 fixed across all states",
    "independent legal transformation set T as report-only relation on P",
    "witnessed obstruction pair (x,y) with p(x)=p(y) and d(x)!=d(y)",
    "W = witnessed obstruction status",
    "A = demonstrated absence status",
    "U = unavailability of witness status",
    "finite observation",
    "mathematical inference",
    "proposed action",
    "report refinement",
    "demand change",
    "unpriced continuation"
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 4,
      "hold": [
        "ex x. ex y. x != y",
        "ex x. ex y. ex z. (x != y and x != z and y != z)"
      ],
      "fail": [
        "all x. all y. x = y"
      ]
    }
  },
  "evidence": "Finite construction within scope: C={0,1,2,3}; D={d0,d1}, d0=(0,0,1,1), d1=(0,0,0,0); P={p0=(0,0,0,0), p1=(0,0,1,1), p2=(0,0,1,0), p3=(0,1,2,3)}; shared context c=7 fixed for every state; T={(p0,p1),(p0,p2),(p1,p3),(p3,p1)} as a report-only relation independent of d. Legal states are P x D. Arrows, since T preserves d: under d0: (p0,d0)->(p1,d0), (p0,d0)->(p2,d0), (p1,d0)->(p3,d0), (p3,d0)->(p1,d0); under d1: the same four arrows with d1. Total: 8 arrows. Finite observation: under d0, W(p0,d0)={(0,2),(0,3),(1,2),(1,3)} up to pair order, W(p1,d0)=empty, W(p2,d0)={(0,3),(1,3)}, W(p3,d0)=empty; under d1 W=empty for every p. Thus (p2,d0) is a T-dead end while still carrying W, and (p1,d0)<->(p3,d0) is a T-cycle at A-status. Mathematical inference: (i) exhaustion of T is not a demonstrated absence A and does not distinguish U from A; (ii) (p0,d0)->(p1,d0) is simultaneously a report refinement (one fiber to two) and complete obstruction removal, so R1 and R2 are not disjoint facts about the arrow; (iii) treating the (p1,d0)<->(p3,d0) cycle as an unpriced continuation U defeats a strict R-decreasing rank; (iv) replacing d0 by d1 erases all W but (p,d0)->(p,d1) is not in T and changes the demand, so it cannot license R2. Proposed action: do not license R2 by 'no local witness' or 'T exhausted'; require a distinct A certificate indexed by the same (C,p,d0,c), and keep W, A, and U distinct. Reject any demand change or refinement that loses the residual witness (0,3) or (1,3) as evidence. This falsifies the sufficiency of 'remove a witnessed obstruction; otherwise build' as two primitive rules within this scope.",
  "kind": "counterexample",
  "next_attack": "Which single typed primitive, if any, can certify A for (C,p,d0) without treating the (p1,d0)<->(p3,d0) cycle as unpriced continuation and without confusing the dead-end (p2,d0) with absence of the residual witness (0,3) or (1,3)?",
  "statement": "Within the stated finite census, the two-rule slogan 'R1 remove a witnessed obstruction; R2 otherwise build' is insufficient: the same T-arrow is both a report refinement and a removal, a dead-end state still carries W, and a demand switch erases W without being a T-arrow; the least sound guard is a distinct A certificate on the unchanged (C,p,d) triple."
}