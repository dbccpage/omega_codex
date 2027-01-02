{
  "kind": "counterexample",
  "statement": "Scope: finite presentations whose status is inferred only from a pair witness or a zero-pair output. The claim that `remove obstruction; otherwise build structure` supplies a sufficient primitive calculus is false: two finite presentations can have identical zero-pair output while one has demonstrated absence of obstruction and the other has an unavailable witness after a presentation change. Nearby case to spare: an unchanged finite domain with a retained witness, or a verified absence under unchanged p,d with an explicit status-indexed audit record; there zero-pair is not ambiguous and the `otherwise` branch is not this failure.",
  "evidence": "Finite observation: in the checked finite model, `Absent`, `Unavailable`, `Bare`, and `Nullity` all map to the same output label (6), while `Witnessed` and `Identity` map to output label 7. Thus `Absent` and `Unavailable` are observationally identical under the pair/zero-pair output, although they are distinct statuses. A concrete finite domain also separates them: M1 has X={0,1}, p(0)=p(1)=0, d(0)=d(1)=0, so there are zero obstruction pairs and absence is genuine. M2 has X={0,1}, p(0)=p(1)=0, d(0)=0,d(1)=1, so (0,1) is a witnessed obstruction pair; after a contraction removes the witness, the observed output is again zero-pair but the status is unavailable witness, not absence. Mathematical inference: no function whose input is only the observed pair/zero-pair output can separate M1 from M2; if the calculus reads zero-pair as absence, it both assumes and concludes absence, making the claimed reduction circular. Proposed action: record status explicitly with X,p,d,x,y and the contraction/renaming map, and permit `otherwise build structure` only for demonstrated absence, never for merely missing witness data.",
  "assumptions": [
    "A report p and demand d are total on a stated finite comparison domain X.",
    "A witnessed obstruction is a pair x,y with p(x)=p(y) and d(x)!=d(y).",
    "Zero-pair output is not itself a status; it may arise from genuine absence, an unrecorded witness, or a presentation contraction.",
    "Removing a case, changing the demand, or weakening acceptance terms can make a failure vanish without solving the original task.",
    "Witness unavailable and demonstrated absence are different statuses.",
    "The finite checker establishes only finite-model separation; it does not by itself establish a claim over infinite domains.",
    "No authority effect is claimed; the proposed audit record is an action proposal, not an assertion of authority."
  ],
  "next_attack": "When a contraction deletes the only obstruction witness x,y, what exact status-indexed record distinguishes that case from a verified zero-pair absence without already assuming that zero-pair means absence?",
  "check": {
    "kind": "fin",
    "payload": {
      "n": 8,
      "pred": {
        "Bare": [0],
        "Witnessed": [1],
        "Absent": [2],
        "Unavailable": [3],
        "Nullity": [4],
        "Identity": [5]
      },
      "rel": {
        "Out": [
          [0, 6],
          [1, 7],
          [2, 6],
          [3, 6],
          [4, 6],
          [5, 7]
        ]
      },
      "hold": [
        "ex x. ex y. ex z. Absent(x) and Unavailable(y) and Out(x,z) and Out(y,z)",
        "ex x. ex y. ex z. Bare(x) and Absent(y) and Out(x,z) and Out(y,z)",
        "ex x. ex y. ex z. Nullity(x) and Absent(y) and Out(x,z) and Out(y,z)",
        "ex x. ex z. Witnessed(x) and Out(x,z)",
        "ex x. ex z. Identity(x) and Out(x,z)",
        "not (ex x. Absent(x) and Unavailable(x))",
        "not (ex x. Witnessed(x) and Bare(x))"
      ],
      "fail": [
        "ex x. Absent(x) and Unavailable(x)",
        "not (ex x. ex y. ex z. Absent(x) and Unavailable(y) and Out(x,z) and Out(y,z))",
        "ex x. ex y. ex z. Witnessed(x) and Absent(y) and Out(x,z) and Out(y,z)",
        "ex x. ex y. ex z. Identity(x) and Absent(y) and Out(x,z) and Out(y,z)"
      ]
    }
  }
}