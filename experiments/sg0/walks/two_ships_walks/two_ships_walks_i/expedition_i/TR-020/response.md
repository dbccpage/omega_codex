{
  "assumptions": [
    "X is the stated comparison domain.",
    "p is the fixed report on X.",
    "d is the fixed demand on X.",
    "A is the fixed acceptance condition.",
    "A witnessed obstruction is a pair x,y with p(x)=p(y) and d(x)!=d(y).",
    "A report refinement may both build and repair.",
    "Coverage and search-completeness must be recorded separately from no produced witness.",
    "Deleting a case, changing d, changing A, or dropping a witness is a task change, not repair.",
    "A typed comparison-event record binds X, d, Act, pointwise p snapshots, witness status, and coverage status."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 4,
      "pred": {
        "P": [0, 1, 2, 3],
        "D": []
      },
      "rel": {
        "C": [[0, 1]]
      },
      "hold": [
        "P(0)",
        "P(1)",
        "P(2)",
        "P(3)",
        "not D(0)",
        "not D(1)",
        "not D(2)",
        "not D(3)",
        "C(0,1)",
        "not C(2,3)"
      ],
      "fail": [
        "C(2,3)"
      ]
    }
  },
  "evidence": "Finite observation: the fin check on n=4 with P={0,1,2,3}, D=empty, C={(0,1)} verifies a covered clean p-equal pair (0,1) and an uncovered clean p-equal pair (2,3); all listed holds are true and C(2,3) fails. This is one finite model, not a global impossibility proof. Mathematical inference: T and C can share separate p/d marginals and a clean final readout while T contains a witnessed obstruction pair and C contains none; therefore any rule keyed only on separate p/d marginals plus no produced witness cannot separate them. Absence of a produced witness on a reduced domain is not demonstrated absence on the original domain, and deleting a case or weakening acceptance is a task change, not repair. Rival account: the only surviving two-rule protocol types Rule 1 with a bound witness pair (x,y) under fixed (X,p,d,A) and requires the witness eliminated without changing X,d,A; Rule 2 fires only with coverage or search-completeness certifying no obstruction on the stated domain, and incomplete coverage yields unknown or blocked, not build. Proposed action: perform one coverage probe on pair (2,3) under fixed X,d,Act and acceptance and return observed-equal, observed-unequal, covered-clean, uncovered-clean, or coverage-unknown. Established: the typed protocol and the distinction between unavailability and demonstrated absence are necessary; the n=4 split falsifies an untyped survivor that collapses no produced witness into absence; equal marginals refute only a classifier keyed solely on those marginals, not a general two-rule world. Excluded: the two-rule account as two primitive rules without typing; any survivor keyed only on separate p/d marginals plus a clean final readout; deletion of a case, changed demand, or weakened acceptance counted as repair; absence on a reduced domain counted as absence on the original. Unresolved: whether Aleph and Aperion can supply the typed record (X,d,Act,p0,p1,S0,S1) for every point and pair (2,3); whether (2,3) is observed-equal, observed-unequal, or coverage-unknown; whether any universal theorem survives beyond finite records; and whether build-structure is an independent primitive or a derived action under the protocol.",
  "kind": "repair",
  "next_attack": "Will Aleph and Aperion supply one typed comparison-event record (X,d,Act,p0,p1,S0,S1) that fixes X,d,Act and acceptance, gives every point in both pointwise snapshots, binds the pair (2,3), and labels its status as observed-equal, observed-unequal, covered-clean, uncovered-clean, or coverage-unknown, so that no build decision can be read from non-detection on a reduced domain?",
  "statement": "The two presentations do not survive as untyped primitive-rule worlds: equal separate p/d marginals plus the same clean no-produced-witness readout cannot distinguish a history with a witnessed obstruction pair from one without, and the n=4 covered-clean pair (0,1) versus uncovered-clean pair (2,3) forces any survivor to bind fixed (X,p,d,A), pointwise initial and final p,d, explicit witness status, and coverage or search-completeness before otherwise build structure; only that typed protocol survives."
}