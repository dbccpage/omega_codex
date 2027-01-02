{
  "assumptions": [
    "finite comparison domain of four elements (scope limited to finite presentations; n=4)",
    "report p and demand d are total maps on the domain; witnessed obstruction is a pair (x,y) with p(x)=p(y) and d(x)!=d(y)",
    "h is an element-level presentation change unless explicitly restricted to a report-level refinement",
    "acceptance-criterion version c is held fixed between compared histories",
    "twin witnesses are distinct obstruction pairs with the same p,d readout",
    "R denotes retracted or version-invalidated witness, N denotes demonstrated finite absence, U denotes indeterminate; R and U are not N",
    "nearby spared case: only one obstruction pair, or an extra observable label distinguishes the twins",
    "proposed action: emit U unless an explicit matching witness or exhaustive set-valued audit removes the ambiguity"
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 4,
      "const": {
        "a": 0,
        "b": 1,
        "c": 2,
        "d": 3
      },
      "map": {
        "p": [0, 0, 0, 0],
        "d": [0, 1, 0, 1],
        "p2": [0, 1, 0, 0],
        "d2": [0, 1, 0, 1],
        "h1": [0, 1, 2, 3],
        "h2": [2, 3, 0, 1]
      },
      "hold": [
        "a!=b",
        "c!=d",
        "p(a)=p(b)",
        "d(a)!=d(b)",
        "p(c)=p(d)",
        "d(c)!=d(d)",
        "all x. p(x)=p(a)",
        "h1(a)=a",
        "h1(b)=b",
        "h2(a)=c",
        "h2(b)=d",
        "p2(h1(a))!=p2(h1(b))",
        "p2(h2(a))=p2(h2(b))",
        "d2(h2(a))!=d2(h2(b))",
        "all x. d(x)=d2(h1(x))",
        "all x. d(x)=d2(h2(x))"
      ],
      "fail": [
        "p2(h1(a))=p2(h1(b))",
        "p2(h2(a))!=p2(h2(b))"
      ]
    }
  },
  "evidence": "Finite observation: p is constant and d=[0,1,0,1], so (a,b) and (c,d) are twin witnessed obstructions. The maps h1 and h2 are both demand-preserving bijections (all x. d(x)=d2(h1(x)) and d(x)=d2(h2(x))), yet h1 sends (a,b) to a p2-separated image while h2 sends it to the still-obstructed twin (c,d), where p2 agrees and d2 differs. Mathematical inference: keeping c fixed does not select between h1 and h2; any pair-only record over (p,d,h,c,x,y) without an independently identified element-level matching can therefore flip the tracked witness between R and a current obstruction, while the global obstruction count remains one. Proposed action: the bridge must carry both twin witnesses and the chosen matching witness, or return U; calling the h1 image N ignores the current c,d obstruction, and choosing h1 because it resolves the tracked pair is a hidden outcome-selection rule. Changed demands are excluded because d2=d; the lost witness is the swapped twin; the nearby case with a single pair or a distinguishing label does not trigger this failure.",
  "kind": "counterexample",
  "next_attack": "If the audit is made set-valued, what exact observable witness state forces a mandatory element-level matching so that an independent renaming cannot flip which twin is R and which remains a current obstruction?",
  "statement": "Within finite presentations with at least two twin witnessed obstructions and fixed acceptance version c, any pair-only bridge over (p,d,h,c,x,y) that does not carry an independently identified element-level matching is underdetermined: demand-preserving independent renamings h1 and h2 leave all report/demand readouts unchanged but send the same tracked pair to a resolved image under h1 and to a still-obstructed twin under h2, so a determinate R-or-obstruction answer is unsound and cannot be reported as N absent an exhaustive set-valued audit."
}