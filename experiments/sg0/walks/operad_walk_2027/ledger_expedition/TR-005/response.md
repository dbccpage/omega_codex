{
  "assumptions": [
    "comparison domain {x,y}",
    "report p and demand d encoded in readout strings",
    "witnessed obstruction: p(x)=p(y) and d(x)!=d(y)",
    "unavailability of a witness and demonstrated absence of obstruction are distinct statuses",
    "middle name m as the shared port",
    "witness status and original-pair flag are not fields of the composed readout table"
  ],
  "check": {
    "kind": "compose",
    "payload": {
      "before": {
        "x": "R0|D0",
        "y": "R0|D1"
      },
      "middle": {
        "m": "R0"
      },
      "after": {
        "z": "R0"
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
  "evidence": "Finite observation: on the displayed two-point table, x and y agree on report R0 (the prefix of R0|D0 and R0|D1) and disagree on demand (D0 vs D1), so x,y is a witnessed obstruction under the stated terms. The graft x->m<-y maps both into the single shared middle name m, whose readout is only R0, and then m->z. Port-level middle agreement succeeds because m is shared. Mathematical inference from this one table: the compose criterion checks only survival of a middle name/readout and does not record that the original pair x,y, the demand distinction, or a witness status was lost. This is not demonstrated absence of obstruction; after composition the relevant status is unavailable or unrecorded. Proposed action: do not accept the graft as admissible; require the middle port to carry (report p, demand d, witness status, original-pair flag), and reject a merge of a witnessed pair unless the acceptor records a sanctioned demand change or an explicit repair. The hidden rule exposed here is that 'middle name exists' silently licenses many-to-one erasure; changing d to make the obstruction disappear would also be a changed task, not a removal of the original obstruction.",
  "kind": "counterexample",
  "next_attack": "What exact recorded tuple (demand d, witness status, original-pair flag) at the shared middle port must the admissibility rule require so that the graft x->m<-y with p(x)=p(y) and d(x)!=d(y) is rejected, while legitimate renaming is not, and how is 'unavailable' distinguished from 'demonstrated absence'?",
  "statement": "Port-level middle agreement alone is not an adequate admissibility rule: the finite compose payload above passes shared-middle agreement while erasing the original witnessed pair and its demand distinction, so a core admissibility rule must add a typed witness-status and original-pair record at the middle port rather than treating a surviving middle name as preservation."
}