{
  "assumptions": [
    "finite presentation π with comparison domain C",
    "report p and demand d on C",
    "witnessed obstruction pair (x,y) satisfying p(x)=p(y) and d(x)≠d(y)",
    "presentation-change map h: π→π′",
    "status record σ carrying the p,d versions, h, and whether the status is W(x,y), R(x,y,h), or N",
    "N is only finite exhaustive zero under the same p,d and current domain; R is a lost/retracted witness or invalidated version, not demonstrated absence"
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 4,
      "const": {
        "a": 0,
        "b": 1,
        "c": 2,
        "d": 3
      },
      "pred": {
        "Current": [0, 1],
        "Lost": [2, 3],
        "Verified": [0, 1],
        "Retracted": [2, 3]
      },
      "map": {
        "p": [0, 0, 1, 1],
        "d": [0, 0, 0, 1]
      },
      "hold": [
        "Current(a)",
        "Current(b)",
        "Lost(c)",
        "Lost(d)",
        "Verified(a)",
        "Retracted(c)",
        "p(a)=p(b)",
        "d(a)=d(b)",
        "p(c)=p(d)",
        "d(c)!=d(d)"
      ],
      "fail": [
        "Verified(c)",
        "Retracted(a)",
        "p(a)=p(c)"
      ]
    }
  },
  "evidence": "Finite observation: this four-point model records a current pair (a,b) with p(a)=p(b) and d(a)=d(b), so it gives zero current obstruction, while a lost pair (c,d) has p(c)=p(d) and d(c)≠d(d), so an obstruction existed and was removed from the current presentation; the Verified/Retracted markers keep those statuses distinct. Mathematical inference: under the stated finite scope, pair-only current output cannot distinguish proven absence from a deleted or version-invalidated witness, because both project to the same zero current pair set; that is an injectivity failure of the output, not a global claim about infinite presentations. A finite exhaustive zero is evidence of absence only when p,d and the current domain are fixed and fully scanned. Proposed action: add the minimal status-versioned audit record containing (x,y,h,p-version,d-version) for R, retain W(x,y) for confrontation, and allow N only after same-version exhaustive zero; under every presentation change or report refinement h, W must become R rather than N, and R must never be coerced to N. Root presentations may be compared only through that record plus the domain map, not through zero-pair output alone; this bridge does not yet establish Aleph, Apeiron, or the Symbol Game reconstruction.",
  "kind": "repair",
  "next_attack": "If a report refinement h keeps the pair (x,y) but changes p so the old equality p(x)=p(y) fails, must the bridge carry the old p-version as R rather than record N, and what exact field prevents that R from being compared as demonstrated absence?",
  "statement": "Within finite presentations, the smallest sufficient bridge is not a pair-only rule or a bare status label but a status-versioned audit record over (p,d,h,x,y) whose transition rule keeps a retracted or version-invalidated witness R distinct from finite exhaustive absence N; any root-presentation equivalence that omits those fields or maps both zero-current outputs to the same class is false."
}