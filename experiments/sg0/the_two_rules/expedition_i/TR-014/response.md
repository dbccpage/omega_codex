{
  "assumptions": [
    "fixed comparison domain C",
    "report p and demand d",
    "witnessed obstruction: pair (x,y) with p(x)=p(y) and d(x)!=d(y)",
    "report refinement may change p and/or d",
    "acceptance terms are held fixed unless explicitly stated",
    "statuses: WITNESSED, UNKNOWN (witness unavailable/truncated), ABSENT (demonstrated absence after complete scan)",
    "host write boundary must make duplicate calls and cost settlement idempotent"
  ],
  "check": {
    "kind": "all",
    "payload": {
      "n": 2,
      "rel": ["O", "W"],
      "hyp": ["all x,y. (W(x,y) -> O(x,y))"],
      "goal": "ex x,y. (O(x,y) and not W(x,y))"
    }
  },
  "evidence": "Strongest falsifier: a finite incomplete-scan model. On C with two observations having the same p and different d, O(x,y) holds, but a truncated write or unavailable witness leaves W empty. The all-checker model satisfies W->O and the goal, so 'no witness observed' does not entail 'no obstruction'. This is the gap between finite observation (what the host recorded), mathematical inference (absence of obstruction), and action ('otherwise build'). The two-rule slogan 'remove obstruction; otherwise, build structure' is not a two-rule world unless the host distinguishes UNKNOWN from ABSENT and fixes the demand. A report refinement can both repair and build in one step, so the branches are not exclusive; changing the demand or weakening acceptance can erase the failure without solving the original task. Host invariants: never start build from UNKNOWN; never settle cost until the removal/build record is committed; duplicate calls with the same scan id and demand version must not re-settle; unknown outcomes must be retried or escalated, not resolved as ABSENT. Nearby case to spare: if the scan is complete over the same domain, report p, and demand d, and no pair satisfies p(x)=p(y) and d(x)!=d(y), then ABSENT is demonstrated and 'build' is allowed. The non-atomic write gap is the interval where obstruction removal is recorded but the corresponding build/settlement record is not; a crash there plus a duplicate call can reorder or double-settle.",
  "kind": "counterexample",
  "next_attack": "Does the host persist a completed-scan flag and demand version atomically with the witness set before choosing 'build', and exactly which transaction boundary prevents a truncated removal record from being replayed as a settlement?",
  "statement": "Aleph and Aperion do not survive a two-rule reading of 'remove obstruction; otherwise, build structure' when witness replacement is allowed: without an explicit UNKNOWN status, a fixed demand version, and an atomic commit boundary, the host can infer absence from an unavailable witness and can both repair and build in one refinement, so the two rules are neither safe nor mutually exclusive."
}