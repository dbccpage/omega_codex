{
  "assumptions": [
    "Minimal comparison domain D={0,1}.",
    "Report p maps D to values with p(0)=p(1).",
    "Demand d maps D to values with d(0)!=d(1), so (x=0,y=1) is a witnessed obstruction.",
    "U means witness unavailable; A means demonstrated absence of obstruction.",
    "Wire dialect is explicit as g38 or legacy.",
    "Decoding must either reject or produce one canonical value; omitted required fields have no hidden default."
  ],
  "check": {
    "kind": "wire",
    "payload": {
      "dialect": "g38",
      "wire": "{\"p\":[0,0],\"d\":[0,1]}"
    }
  },
  "evidence": "Finite observation: a decoder accepts or refuses one inscription and may emit a readout. Mathematical inference: acceptance, omission, or a null/default field proves only what the canonical decoder maps, not that no obstruction exists on D. Action: rejecting, repairing, deleting a case, changing d, or building structure changes the protocol or task. Smallest distinguishing input pair: I0=(g38, wire={\"p\":[0,0],\"d\":[0,1]} with witness field omitted) and I1=(g38, wire={\"p\":[0,0],\"d\":[0,1],\"witness\":\"U\"}). If I0 and I1 both decode to A, or if I0 alone defaults to A, the exact witness (0,1,p(0)=p(1),d(0)!=d(1)) is erased at the boundary; then 'remove obstruction' is satisfied by parser defaulting, not by report refinement. If legacy interprets the same bytes with a different default or duplicate-key last-wins behavior, dialect confusion or serialization ambiguity performs replay substitution: the same inscription can lose or forge absence. Protocol invariant worth checking: reject omitted required witness; give U and A distinct encodings; bind decoded witness (x,y,p,d,status) to dialect and demand; never infer A from U or from no observed witness on finite S; and never allow a demand change, case deletion, or weakened acceptance to count as repair without preserving the original colliding pair and old demand. Prior step 4's move from observed non-witnessing on S to structure-building is invalid until U and A are separated.",
  "kind": [
    "counterexample",
    "question"
  ],
  "next_attack": "For I0 and I1, does the wire decoder reject the omitted-witness case and, if it accepts explicit U, preserve U rather than A while binding dialect, domain, p, d, and the exact pair (x=0,y=1) against replay?",
  "statement": "The Aleph/Aperion two-rule account is unsound at the protocol boundary unless g38 and legacy either reject or canonically bind the exact witness (x,y,p,d) and distinguish U from A: otherwise a missing or dialect-substituted witness can make an obstruction vanish without any report refinement, so 'remove obstruction' becomes parser erasure rather than one of two primitive rules."
}