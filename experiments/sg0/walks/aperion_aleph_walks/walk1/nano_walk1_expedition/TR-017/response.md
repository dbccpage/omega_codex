{
  "assumptions": [
    "Scope: finite A, B, C; p:A→B and d:A→C are total reports on the stated comparison domain A.",
    "Witnessed obstruction: a pair x,y∈A with p(x)=p(y) and d(x)≠d(y).",
    "Missing-image point: y∈B with not ex x. p(x)=y.",
    "No-obstruction: no witnessed obstruction exists.",
    "A presentation change may keep the assignment table of p while changing the stated target B.",
    "AuthorityEffect=None: this is a diagnostic finding, not an execution or permission claim."
  ],
  "check": {
    "kind": "all",
    "payload": {
      "n": 2,
      "map": ["p", "d"],
      "hyp": [
        "all x. all y. (p(x)=p(y) -> d(x)=d(y))"
      ],
      "goal": "all y. ex x. p(x)=y"
    }
  },
  "evidence": "Finite observation: at n=2 take p(0)=p(1)=0 and d(0)=d(1)=0. The no-obstruction hypothesis is true, while the goal is false because 1 has no p-preimage. The same assignment table can be presented as p:A→{0}, where no missing-image point exists, or as p:A→{0,1}, where 1 is a missing-image point. Thus the finite observation of p and d does not determine whether the no-obstruction predicate reports an exhausted report or a missing image. Changing d(1) to 1 creates the witnessed pair (0,1); deleting case 1 removes that witness without repairing what remains, so a lost witness must not be counted as an obstacle removed. On the ordinary reading no-obstruction only makes d constant on each p-fiber; it licenses a factor on range(p), not a global factor and not a collision witness. If A and B are forced to be the same finite carrier with total maps, injectivity already forces surjectivity, so the evaluator cannot exhibit an injective missing-image boundary at all; that boundary requires an explicitly larger B or a separate report-set predicate. If C has one value, global uniqueness can still hold despite a missing-image point, so uniqueness cannot be made equivalent to report exhaustiveness without an extra condition on C. The hidden rule is that B is silently identified with range(p), the whole carrier, or a padded target. The nearby case to spare is one where B is explicitly fixed to range(p) and every A-case is retained; then no-obstruction already gives no missing-image point and the factor on range(p) is global, so the build branch is licensed. A further spared case is |C|=1 with a missing point when only uniqueness of the global factor, not exhaustiveness, is at issue.",
  "kind": "counterexample",
  "next_attack": "Which primitive records whether B was fixed in advance or merely supplied as the padded target of p, and can it retain a missing-image witness y alongside any fiber pair x,y when B is changed by a presentation?",
  "statement": "Under the stated finite setup, a no-obstruction observation does not determine diagonal behavior unless B is fixed independently of range(p): the same assignment table with no witnessed obstruction can be presented as exhaustive over range(p) or as having a missing-image point. Therefore 'otherwise build' may be executed only under the retained-witness and fixed-B condition; when B=range(p), or when |C|=1 for the uniqueness question, the failure signature does not apply."
}