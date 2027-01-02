{
  "assumptions": [
    "Fix a comparison domain X, a report p:X->P, and a demand d:X->D; equality on P and on D is part of the stated setup, not hidden.",
    "A witnessed obstruction is an ordered pair (x,y) in X x X with p(x)=p(y) and d(x)!=d(y).",
    "Witness unavailability is not demonstrated absence of obstruction: a failed search is not a proof over X.",
    "Report refinement, case removal, demand change, and acceptance weakening are presentation/action changes; none may count as solving the original p,d unless the original witness and domain are audited.",
    "Host machinery priced: X, p, d, codomains P,D, equality/inequality judgments, pairing/witness existence, distinguishability of unavailable vs absent witness, and an audit record retaining old/new p,d,X and acceptance terms.",
    "A factor map q:P->D would force p(x)=p(y) => d(x)=q(p(x))=q(p(y))=d(y), so the displayed witness blocks factorization."
  ],
  "check": {
    "kind": "factorization",
    "payload": {
      "reports": {
        "x": "0",
        "y": "0"
      },
      "readouts": {
        "x": "0",
        "y": "1"
      }
    }
  },
  "evidence": "Finite observation: the checker tables give p(x)=p(y)=0 while d(x)=0 and d(y)=1, so (x,y) is an exact witnessed obstruction. Mathematical inference: any q:P->D with d=q composed with p would imply d(x)=d(y), contradicting the witness; therefore the finite readout does not factor through the finite report. But this shows only this witness, not obstruction-free X; proving absence requires exhaustiveness over X or a general argument, not failure to find a pair. Proposed action: if a repair refines p to separate x,y, removes x or y from X, changes d so d(x)=d(y), or weakens acceptance to ignore d(x)!=d(y), the failure can vanish while the original p,d,X obstruction remains. That is presentation change or changed demand, not elimination, unless an explicit audit preserves the original witness and states the new acceptance terms. Strongest falsifier to the two-rule slogan: one report refinement can both build structure and repair a factorization failure; conversely a case-removal/demand-change can make the failure vanish without solving anything. Thus 'remove obstruction; otherwise build structure' is not two primitive rules without the witness-preservation audit and an explicit unavailable-vs-demonstrated-absent distinction. First usable difference: d(x)!=d(y). First comparison: the p-identical pair p(x)=p(y) against that demand difference.",
  "kind": "conjecture",
  "next_attack": "When you claim a refinement or removal eliminated this obstruction, what exact audit record shows that the original pair (x,y), original p, original d, and original X were not silently discarded or weakened? If you have no such record, produce a countermodel where the failure vanishes under the new presentation while the original obstruction remains.",
  "statement": "Below the current root antichain, take as primitive the witnessed obstruction pair (x,y) on fixed X,p,d with p(x)=p(y) and d(x)!=d(y). The first usable difference is d(x)!=d(y); the first comparison is p(x)=p(y) versus d(x)!=d(y). Any refinement, case removal, demand change, or acceptance weakening that makes this pair vanish is a presentation change unless it is audited against the original witness and terms; unavailability of a witness is not demonstrated absence of obstruction."
}