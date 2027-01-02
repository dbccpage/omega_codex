{
  "assumptions": [
    "The comparison domain contains bulk ingest DEF-OP-01 and a nearby ingest that should be spared.",
    "A report p maps each compared case to its observed Lift-without-Forget outcome.",
    "A demand d maps each compared case to its required admission/refusal result.",
    "A witnessed obstruction is a pair x,y with p(x)=p(y) and d(x)≠d(y).",
    "A finite observation is the probe readout on observed cases only.",
    "A mathematical inference quantifies over the stated comparison domain.",
    "The proposed action is a verdict that admission-guarded self-hosting would refuse DEF-OP-01.",
    "A report refinement can both build structure and repair an obstruction.",
    "Unavailability of a witness is not demonstrated absence of obstruction."
  ],
  "check": {
    "kind": "factorization",
    "payload": {
      "reports": {
        "DEF-OP-01": "same-report",
        "nearby-spared": "same-report"
      },
      "readouts": {
        "DEF-OP-01": "demand-refuse",
        "nearby-spared": "demand-admit"
      }
    }
  },
  "evidence": "Finite observation: the AlephIR Lift-without-Forget probe supplies only observed report values p on finitely many cases; it does not supply the full p,d pair over the comparison domain. Mathematical inference: the factorization payload is a witnessed obstruction, since p(DEF-OP-01)=p(nearby-spared) while d(DEF-OP-01)≠d(nearby-spared). Any admission rule depending only on p cannot refuse DEF-OP-01 while sparing the nearby case. Proposed action: concluding that admission-guarded self-hosting would have refused DEF-OP-01 is therefore unjustified unless the verdict names the hidden extra rule or a report refinement that separates the pair. A report refinement could both build and repair, but it changes p and is not evidence about the original guard. Dropping the nearby case, changing d from refuse to flag, or weakening acceptance terms to merely 'admit somewhere' makes the obstruction vanish without solving the original refusal task. The probe's lack of a witness is unavailability of a witness, not demonstrated absence of obstruction; only a completed domain-wide check could demonstrate absence.",
  "kind": "counterexample",
  "next_attack": "Which exact pair x,y in the stated comparison domain gives p(x)=p(y) and d(x)≠d(y), and does the claimed admission guard use only p or a hidden rule outside the Lift-without-Forget probe?",
  "statement": "A refusal verdict for DEF-OP-01 from the AlephIR Lift-without-Forget probe is invalid unless the probe supplies a witnessed obstruction on a comparison domain containing DEF-OP-01 and the nearby case it must spare, or explicitly refines p to separate them."
}