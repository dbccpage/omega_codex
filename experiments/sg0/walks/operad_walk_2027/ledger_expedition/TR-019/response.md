{
  "assumptions": [
    "p is the base readout string exposed to the compose checker; d is the demand enriched with budget, grade-compatibility, and lifecycle conditions.",
    "A witnessed obstruction is a pair x,y with p(x)=p(y) and d(x)!=d(y).",
    "Finite observation is limited to what the compose checker returns on the supplied before/middle/after tables.",
    "Mathematical inference is the claim about whether the enriched structure is still the same ordinary coloured planar operad.",
    "An ordinary coloured planar operad has total associative composition and units; a partial or enriched operad has typed hom data plus composition and admissibility structure.",
    "Proposed action means either declaring cost/grade/lifecycle inert decoration or representing them in a typed enriched/partial operad with machine-readable rejection certificates."
  ],
  "check": {
    "kind": "compose",
    "payload": {
      "before": {
        "x": "0",
        "y": "0"
      },
      "middle": {
        "m": "0"
      },
      "after": {
        "z": "0"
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
  "evidence": "Countermodel and scope split. Finite observation: this payload exposes only p=0 at every name, so a readout-preserving compose checker can accept the shared-middle collapse x,y -> m -> z; it cannot observe x=(cost 2, grade A, life [0,2]) versus y=(cost 3, grade B, life [2,4]). Mathematical inference: under enriched demand d those attributes make x,y a witnessed obstruction, p(x)=p(y) but d(x)!=d(y), because grade is incompatible, combined cost 5 exceeds budget 4, and no single lifecycle slot is certified. The collapse erases that witness and would be an invalid enriched graft. Therefore cost/grade/lifecycle can be an orthogonal axis only if they form an independent monoidal enrichment with a defined total composition, unit, and laws for both planar operations; if budget, grade, or lifecycle gates composition, the result is a V-enriched or partial operad, or refined colours carrying admissibility, not the same ordinary coloured planar operad. If the defender replies that it is the same operad after forgetting the enrichment, the demand has been changed and the original claim about enriched grafts is not established. Proposed action: type the colours/ports and hom objects, specify the monoidal product and admissibility predicate for cost/grade/lifecycle, and require a machine-readable residual tuple plus witness or rejection certificate in the readout grammar so the collapse cannot pass. This does not assert the checker is globally unsound; it is a finite under-specified-readout countermodel, consistent with the prior collapse finding.",
  "kind": "counterexample",
  "next_attack": "What exact typed enriched-operad signature—monoidal category for cost/grade/lifecycle, colour and port types, unit, composition operations for both planar grafts, admissibility predicate, and machine-readable rejection certificate—must be present so a budget, grade, or lifecycle failure cannot pass a readout-string-only compose check?",
  "statement": "[NON-CORPUS] Costs, grades, and lifecycle cannot be an orthogonal axis on the same ordinary coloured planar operad as stated: they either remain inert labels that cannot certify enriched grafts, or they gate and combine under composition and thereby require a typed V-enriched or partial operad (or refined colours) with explicit monoidal composition and rejection certificates."
}