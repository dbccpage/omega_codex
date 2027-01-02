{
  "assumptions": [
    "Fix a comparison domain D, report p, and demand d; a witnessed obstruction is a pair x,y with p(x)=p(y) and d(x)!=d(y).",
    "One proposed operation schema has five fields: ports, guard, effects, obligations, evidence.",
    "A compose law shares a middle term between first and second; the shared middle must be typed by the full input/output signature, including demand and witness status.",
    "Readout tables are finite observations of report strings; they do not by themselves establish preservation of d or absence of a witness."
  ],
  "check": {
    "kind": "compose",
    "payload": {
      "before": {
        "x": "amber",
        "y": "amber"
      },
      "middle": {
        "m": "amber"
      },
      "after": {
        "u": "amber"
      },
      "first": {
        "x": "m",
        "y": "m"
      },
      "second": {
        "m": "u"
      }
    }
  },
  "kind": "counterexample",
  "statement": "The five-field schema cannot express forge, sieve, and DemandRewrite.compose as one operation law if composition checks only that readout tables share a middle name: the failed graft x->m<-y with p(x)=p(y) and d(x)!=d(y) passes the compose check while destroying the witness, and the schema has no field that distinguishes this from legitimate renaming or a changed demand d'.",
  "evidence": "Finite observation: the supplied compose payload is accepted by the readout-composition check: before x and y both read amber, first maps both to shared middle m, second maps m to u, and after u reads amber. Mathematical inference: that acceptance is only equality of report values in the table; it does not imply d(x)=d(y), preservation of d, or evidence of absence of the original obstruction. On D={x,y}, set d(x)=0 and d(y)=1; x,y form a witnessed obstruction for p. The first graft merges them at m, so any after report that has only u cannot recover the pair. If d is changed to d' with d'(x)=d'(y) or y is removed, the collision vanishes but the original obstruction was not solved. Thus the protected readout can report 'unavailable witness' rather than 'demonstrated absence'; the finite table alone cannot distinguish them. Proposed action: reject this one-schema unification unless the middle port is typed by the full demand/readout signature and witness-status obligation, and compose rejects any merge whose preimage contains p-equal but d-unequal points unless the evidence explicitly records the original witness and the demand change.",
  "next_attack": "For the same before table and maps, what exact recorded values at m for (d, witness status, original-pair flag) would make the compose checker reject the graft, or else label the readout 'demonstrated absence' on the original D rather than 'unavailable witness'?"
}