{
  "assumptions": [
    "fixed report p and demand d on a stated comparison domain",
    "witnessed obstruction: x,y with p(x)=p(y) and d(x)!=d(y)",
    "report refinement can build and repair",
    "coloured planar operad with operation records as colours",
    "admission as composition guard",
    "shared middle object m"
  ],
  "check": {
    "kind": "compose",
    "payload": {
      "before": {
        "x": "p=red",
        "y": "p=red"
      },
      "middle": {
        "m": "p=red"
      },
      "after": {
        "z": "p=red"
      },
      "first": {
        "x": "m",
        "y": "m"
      },
      "second": {
        "m": "z"
      }
    }
  },
  "evidence": "Finite observation: on comparison domain {x,y}, p(x)=p(y)='red' and d(x)=0, d(y)=1. The compose payload records only p='red' in before, middle, and after, and admits the graft x->m<-y followed by m->z. Mathematical inference: an admission guard reading only those readout strings has the same input under (i) a legitimate renaming with d constant and (ii) this witness-destroying graft with d(x)!=d(y); therefore shared-middle equality of p cannot certify preservation of d or retention of the original pair. Treating m's receipt as 'obstruction removed' is a changed demand plus a lost witness, not a solution on fixed (p,d). Proposed action: make d and witness/original-pair status typed fields of the operation record colour, and make composition reject a many-to-one graft when d differs unless it carries an explicit receipt retaining x,y or an exhaustive rejection certificate.",
  "kind": "counterexample",
  "next_attack": "For this exact compose payload and the recorded table d(x)=0,d(y)=1, which field does the proposed self-hosting admission guard read at m to reject the graft, and what is its recorded value?",
  "statement": "A coloured planar operad whose operation-record colours expose only readout strings and whose composition guard checks only a shared middle name cannot unify Omega Engine, Woland, and Symbol Game on the stated terms: it passes the graft x,y->m when p(x)=p(y) and d(x)!=d(y), so it cannot distinguish legitimate renaming from destruction of the witnessed obstruction unless d, witness status, and original-pair status are typed, guard-visible fields."
}