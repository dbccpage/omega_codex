{
  "assumptions": [
    "Fix a comparison domain X, report p, and demand d; a witnessed obstruction is a pair (x,y) with p(x)=p(y) and d(x)!=d(y).",
    "Report refinement can both build and repair, so it cannot by itself supply two primitive rules.",
    "A case removal, demand change, or acceptance weakening that makes the pair vanish is a presentation change unless audited against the original X,p,d,x,y and the renaming/contraction map.",
    "Witness unavailable and demonstrated absence of obstruction are distinct statuses."
  ],
  "check": {
    "kind": "rewrite",
    "payload": {
      "before": {
        "x": "0",
        "y": "1"
      },
      "after": {
        "x": "0"
      },
      "mapping": {
        "x": "x",
        "y": "x"
      }
    }
  },
  "evidence": "Finite observation: the rewrite table before={x:0,y:1}, after={x:0}, mapping x->x and y->x removes the x,y pair while forcing y's readout 1 onto the surviving x readout 0; this is a failed graft or lost witness, not an obstruction removal. Mathematical inference: from a zero-pair table one cannot infer 'no obstruction', because the no-carrier/no-evaluator case also has zero witnessed pairs and is observationally identical on this finite table. Proposed action: 'otherwise, build structure' therefore consumes a nonprimitive disjunction of 'audited absence' and 'witness unavailable' and can hide case removal or demand change as construction. Missing bridge: an explicit status-indexed move from available pair, audited absence, and unavailable witness to different continuations, retaining X,p,d,x,y and the exact map. The highest target now reachable is a repair with status and audit records, not a continuation calculus.",
  "kind": "counterexample",
  "next_attack": "When the obstruction pair disappears, what exact status-indexed audit record retains X,p,d,x,y and the contraction map and distinguishes 'no obstruction' from 'witness unavailable'?",
  "statement": "The two-rule branch 'remove obstruction; otherwise, build structure' is not a sufficient primitive calculus: its zero-pair case merges witness unavailable with genuine no obstruction, and its otherwise-action is not status-indexed against presentation change."
}