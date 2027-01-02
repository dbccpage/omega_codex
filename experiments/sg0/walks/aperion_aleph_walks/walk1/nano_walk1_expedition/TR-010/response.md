{
  "assumptions": [
    "D finite domain",
    "c fixed acceptance version",
    "p report map",
    "d demand map",
    "W finite observed witness set of marked pairs",
    "x,y tracked pair in D",
    "h presentation-change map carrying marks",
    "sigma_W(x,y) three-valued confrontation status",
    "MINUS: removal licensed only by a witnessed obstruction",
    "BRIDGE: continuation across a presentation change carrying the tracked mark",
    "EQ: equality of report/demand and fixed acceptance c",
    "MARK: element-level marking of {x,y} and its image under h"
  ],
  "check": {
    "kind": "all",
    "payload": {
      "n": 3,
      "rel": ["R", "Q", "O"],
      "hyp": [
        "all x. Q(x,x)",
        "all x. all y. (O(x,y) <-> (R(x,y) and not Q(x,y)))"
      ],
      "goal": "all x. all y. (O(x,y) -> (x != y and R(x,y) and not Q(x,y)))"
    }
  },
  "evidence": "Finite-observation countermodel to the naive 'otherwise, build structure' branch: let D={0,1}, fix c, set p(0)=p(1)=0, d(0)=0, d(1)=1, and let W be empty. No witness appears in W, but (0,1) is an obstruction in D x D. Hence the status is ? for the untracked pair, not 0; changing W to drop (0,1) is a lost witness, not an elimination, and changing d to a constant makes the failure vanish only by changing the demand. Decidability: if D is finite, W=D x D, and p,d have decidable equality, enumerate W and decide each pair; if W is a proper subset, only local statuses on W are decidable, so global 'no obstruction' is not licensed. Totality is therefore only on W after confrontation; absence of an available witness is ?, while demonstrated absence on W is 0. The bounded check confirms only the strictness and definitional consequence O(x,y)->x!=y for sizes 1..3; it does not prove global completeness beyond that scope.",
  "kind": "repair",
  "next_attack": "What exact certificate, beyond W=D x D, can license global no-obstruction on a finite D under fixed c,p,d when the observed W is incomplete?",
  "statement": "Within the finite scope of a presentation (D,c,p,d,W), the slogan 'remove obstruction; otherwise, build structure' is not a total two-rule calculus. Confrontation must first mark a witnessed pair {x,y} in W and carry the image marks h(x),h(y). Evaluation is then the three-valued sigma_W: 1 iff (x,y) in W, p(x)=p(y), and d(x)!=d(y); 0 iff (x,y) in W and either p(x)!=p(y) or d(x)=d(y); ? otherwise. On W, with decidable p,d equality and W-membership, this is total and decidable; a global no-obstruction claim is licensed only by full coverage W=D x D or an equivalent certificate with c,p,d unchanged. An unmarked pair-only bridge h is underdetermined against twin flip, and a witness that disappears after h is ?, not 0. Thus removal is allowed only for sigma=1, the 'otherwise' branch is only 'no witnessed obstruction in W', and 'build structure' is a separate priced continuation rather than a primitive alternative; refinement may both repair and build."
}