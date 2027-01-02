{
  "assumptions": [
    "Fix a stated comparison domain X with report p:X→string and demand d:X→typed demand; x,y∈X.",
    "A witnessed obstruction is a pair (x,y) with p(x)=p(y) and d(x)≠d(y); witness status and original-pair flag are separate typed data unless an explicit string grammar encodes them.",
    "Under the rewrite schema, before and after are maps from input names to string results and mapping is from before names to after names; compose additionally carries before/middle/after readout tables and first/second maps sharing a middle name.",
    "No supported checker schema records d-value, witness status, original-pair flag, or non-reducible certificate except as opaque strings, and no grammar for those strings is stated.",
    "Unavailability of a retained witness differs from demonstrated absence of obstruction, and changing demand d or weakening acceptance can make a failure vanish without solving the original task."
  ],
  "check": {
    "kind": "rewrite",
    "payload": {
      "before": {
        "x": "p0",
        "y": "p0"
      },
      "after": {
        "m": "p0"
      },
      "mapping": {
        "x": "m",
        "y": "m"
      }
    }
  },
  "evidence": "Finite observation: the rewrite table records only p(x)=p(y)=p(m)=\"p0\" and the many-to-one graft x→m←y. If the checker admits many-to-one mappings with equal string readouts, it passes, while d(x)≠d(y), witness status, and original-pair flag are absent from the payload. Mathematical inference: this shows only that this particular p-only encoding loses those observations; it does not prove the five-field schema cannot express witness-preserving composition. Since string results are unconstrained, the admissible encoding \"p0|d0|w1|o1\" versus \"p0|d1|w1|o1\" can force a mismatch at a shared middle and reject the graft. Impossibility therefore requires a hidden rule restricting readouts to p-only strings or allowing merges to erase d/witness. Proposed action: record typed not-attested fields for d-value, witness status, original-pair flag, and certificate (or an explicit readout-string grammar), and do not infer demonstrated absence or a global operation-law failure from this one finite pass.",
  "kind": "counterexample",
  "next_attack": "What exact admitted readout-string grammar and machine-readable tuple (d-value, witness status, original-pair flag, certificate) does the rewrite/compose checker use, and why would {\"x\":\"p0|d0|w1|o1\",\"y\":\"p0|d1|w1|o1\"}→{\"m\":\"p0|d0|w1|o1\"} be admitted or rejected?",
  "statement": "Without a recorded readout-string grammar or typed witness/d fields, the claim that the five-field receipt schema cannot express witness-preserving compose is unproven: a p-only graft passes, but a full-tuple string encoding can be an admissible countermodel that rejects it, so the finite pass establishes only lost observation under an under-specified encoding."
}