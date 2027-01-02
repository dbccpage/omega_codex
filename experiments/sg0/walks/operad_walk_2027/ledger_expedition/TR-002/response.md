{
  "assumptions": [
    "The fixed comparison domain is D={x,y}; claims about Glyph and E3 here are restricted to D, not extrapolated to larger domains.",
    "A revealed colour is given by p:D->Colour; a demand is d:D->DVal; a witnessed obstruction is an ordered pair (u,v) with p(u)=p(v) and d(u)!=d(v).",
    "'Name-only colour legality' means a bijection sigma preserves colour labels/equality and nothing else about d, witness provenance, or acceptance status.",
    "Witness statuses are distinct: witnessed obstruction, demonstrated absence on the original D after every pair is checked, and unavailable/unknown when a case or witness is missing.",
    "The rewrite check below certifies only name-only colour compatibility; it is not by itself a semantic merge certificate."
  ],
  "check": {
    "kind": "rewrite",
    "payload": {
      "before": {
        "x": "amber",
        "y": "amber"
      },
      "after": {
        "x": "amber",
        "y": "amber"
      },
      "mapping": {
        "x": "y",
        "y": "x"
      }
    }
  },
  "evidence": "Countermodel against a name-only merge test. On D={x,y}, let Glyph have p(x)=p(y)=amber, d(x)=0, d(y)=1. Then (x,y) is a witnessed obstruction. Let sigma swap x and y. Let E3-A have p'(x)=p'(y)=amber, d'(x)=d'(y)=0. Finite observation: sigma is legal for name-only colours because both endpoints are amber, and the rewrite payload passes: after[sigma(x)]=amber=before[x] and after[sigma(y)]=amber=before[y]. Mathematical inference on D: E3-A has no pair with equal report and unequal demand; its only absence claim is demonstrated absence on D, obtained by changing d(y) from 1 to 0. The demand transport under sigma already fails at x: Glyph's d(x)=0 would require d'(sigma(x))=d'(y)=0 (which happens), while Glyph's d(y)=1 would require d'(sigma(y))=d'(x)=1, but d'(x)=0. Proposed action: refuse sigma as a Glyph-to-E3 merge certificate and reject any merge verdict based only on colour names. Colours cannot carry only names: their occurrences must retain witness status and be tested against demand preservation at named endpoints. If instead y is removed or its witness is not checked, that is an unavailable-witness status, not demonstrated absence; calling it absence changes the demand/domain or weakens acceptance. Hidden rule exposed: the name-only rewrite test silently assumes demand and witness availability are irrelevant or invariant, and neither assumption is justified. This is a countermodel to the testing rule, not a claim that the unshown production E3 must equal E3-A; production E3 must supply the missing demand and witness-status data or the merge remains unlicensed."
  ,
  "kind": "counterexample",
  "next_attack": "On the original domain D with y retained, what recorded values of d'(x) and d'(y) make E3's protected readout 'demonstrated absence' rather than merely 'unavailable witness'?",
  "statement": "A name-only colour merge of Glyph and E3 is unsound and must be refused unless E3 preserves the demand relation on the original D and supplies explicit witness status: sigma swaps two amber names, passes every colour-name test, yet erases a witnessed obstruction by changing d and cannot be distinguished from legitimate renaming by colour labels alone."
}