{
  "assumptions": [
    "AuthorityEffect=None: no witness, status label, or finite check authorizes changing the demand or treating an unavailable search as a proof.",
    "Fix X, B, report p:X->B, and demand d:X->C. A witnessed obstruction is w=(x,y) with p(x)=p(y) and d(x)!=d(y).",
    "A refinement p' satisfies p'(u)=p'(v) => p(u)=p(v). 'proved_absent' means no obstruction pair exists anywhere in X; it is not the same as unavailable, unsearched, or removed_witness for one pair.",
    "R1 consumes p,d,B,w and may output only a refinement separating x,y while retaining the original p,d,B,w as records and reporting removed_witness. R2 builds f:B->C only after proved_absent and with an explicit sigma:B\\range(p)->C.",
    "An element y_B in B\\range(p) is a missing-image witness only while it remains outside range(p); using y_B in a refinement changes that status."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 4,
      "rel": {
        "B": [[0], [1], [2]]
      },
      "map": {
        "p": [0, 0, 1, 1],
        "d": [0, 1, 0, 1],
        "q": [0, 2, 1, 3]
      },
      "hold": [
        "ex x. ex y. p(x)=p(y) and d(x)!=d(y)",
        "ex b. B(b) and all x. p(x)!=b",
        "ex x. ex y. ex z. ex w. p(x)=p(y) and d(x)!=d(y) and p(z)=p(w) and d(z)!=d(w) and p(x)!=p(z)",
        "all x. all y. (q(x)=q(y) -> x=y)",
        "ex x. not B(q(x))"
      ],
      "fail": [
        "all x. B(q(x))"
      ]
    }
  },
  "evidence": "Finite observation: on X={0,1,2,3}, B={0,1,2} marked by B, p=(0,0,1,1), d=(0,1,0,1), the pairs (0,1) and (2,3) are witnessed obstructions and y_B=2 is outside range(p). Renaming the four points and three B-labels preserves this profile, so neutral isomorphism does not remove it. Mathematical inference: any refinement separating both pairs while preserving the old p-distinction must use four distinct report values, but B has only three. The spare value y_B can split at most one obstruction; doing so consumes y_B and leaves the other obstruction present. The all-distinct split q has q(3)=3 outside B, so it is not an admissible fixed-B refinement. Proposed action: outputting removed_witness for (0,1) is not proved_absent; R2 cannot license a total factor while (2,3) remains, and if y_B is consumed by a split then any freedom sigma(y_B) is gone because the new preimage fixes the value. Reversing order also fails because R2 refuses while any obstruction exists. Changing d to collapse each pair, or dropping one pair, makes the obstruction vanish but solves a different demand or loses a witness; unavailable is not proof. Composition therefore has no order that keeps all of p,d,B,w,y_B and the build status unchanged. Spared nearby case: with one obstruction only, or with proved_absent plus explicit sigma and y_B still missing, R1 or R2 respectively can proceed; with |B|>=4 the two-obstruction split fits B.",
  "kind": "counterexample",
  "next_attack": "Which primitive records both the codomain-capacity invariant and the provenance of y_B so that a single removed_witness is never promoted to proved_absent, while the one-obstruction and supplied-sigma cases are still allowed?",
  "statement": "Scope: finite fixed-B profiles with a report p, a fixed demand d, a witnessed obstruction w, and a missing-image point y_B. In this scope a single removed_witness result is not a certificate of proved_absent and cannot license the R2 'otherwise build' branch. The four-point/two-obstruction, three-value-B profile is the counterexample; the nearby single-obstruction case and an already proved-absent case with explicit sigma are spared."
}