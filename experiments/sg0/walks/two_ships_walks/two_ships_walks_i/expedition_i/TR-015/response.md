{
  "assumptions": [
    "X is the fixed comparison domain; p is the report and d the demand identity on X.",
    "A witnessed obstruction is an ordered pair x,y in X with p(x)=p(y) and d(x)!=d(y).",
    "Demand replacement means d0 is replaced by d1; demand retreat occurs when a clean final record is obtained only by changing d while p is unchanged.",
    "Priority semantics: repair fires when a trusted initial obstruction witness exists; otherwise build fires. Exclusive semantics is not assumed.",
    "A joint record must bind the same X, action, trusted initial pointwise (p0,d0) snapshot, and final pointwise (p1,d1) snapshot.",
    "'No witness found' and 'obstruction demonstrated absent' are distinct statuses.",
    "The rival is scoped only to immutable demand and a fixed finite X; it does not classify demand replacement as repair."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "rel": {
        "SameP": [[1, 1], [1, 1]],
        "SameD0": [[1, 0], [0, 1]],
        "SameD1": [[1, 1], [1, 1]]
      },
      "pred": {},
      "map": {},
      "const": {},
      "hold": [
        "ex x. ex y. (SameP(x,y) and not SameD0(x,y))",
        "all x. all y. (SameP(x,y) -> SameD1(x,y))",
        "ex x. ex y. (not SameD0(x,y) and SameD1(x,y))"
      ],
      "fail": [
        "all x. all y. (SameP(x,y) -> SameD0(x,y))",
        "ex x. ex y. (SameD0(x,y) and not SameD1(x,y))"
      ]
    }
  },
  "evidence": "Bounded rival: a joint fixed-domain, event-bound classifier with immutable demand and priority semantics. Its minimum typed input is (X, d, Act, p0, p1, S0, S1), where S0 and S1 each report witness-present, demonstrated-absent, or unavailable over all pairs in X; priority repair/build classifies the action only after the initial and final pointwise p-d records are bound. Separating comparison: the two-point model has SameP constant, so p is unchanged; SameD0 distinguishes the points, giving an initial witnessed obstruction; SameD1 identifies them, giving a final-clean record. Thus a demand-constantizing change produces 'final clean, p unchanged' and would be mislabelled as repair by a final-record rule that omits immutable demand identity and the initial record. This is a lost observation, not a successful two-rule classification. The rival also separates from marginal-only accounts because equality of p and d marginals cannot recover the pair-level incidence needed to establish either presence or demonstrated absence of an obstruction; witness unavailability remains a third status. The rival does not defeat priority semantics when one action both removes an obstruction and refines p: repair takes priority only if S0 records a trusted obstruction. It fails outside its scope—demand replacement, unknown demand identity, changed X, or an untrusted/incomplete initial record—where neither 'repair' nor 'build' is licensed as solving the original task.",
  "kind": "repair",
  "next_attack": "Will Aleph and Aperion fix X and d, supply one typed record (X,d,Act,p0,p1,S0,S1) binding the action and every pair in both snapshots, and state how S0='unavailable' is kept distinct from S0='demonstrated absent'?",
  "statement": "The strongest surviving competitor is not a two-rule account keyed on p/d marginals or final witnesses; within the bounded scope of fixed X and immutable d, it is a joint initial/final pointwise classifier with an action binding and three-valued witness status, using priority rather than exclusive repair/build. It survives only there: any demand-changing clean final record is demand retreat, not repair, and an unavailable initial witness cannot license the 'otherwise build' branch."
}