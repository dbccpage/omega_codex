{
  "assumptions": [
    "comparison domain D is fixed before testing",
    "report p maps each x in D to a report value",
    "demand d maps each x in D to a demand value",
    "a witnessed obstruction is a pair (x,y) in D^2 with p(x)=p(y) and d(x)!=d(y)",
    "R(x,y) abbreviates 'p(x)=p(y) and d(x)!=d(y)'",
    "finite observation records only evaluated values and pairs in the observed domain",
    "mathematical inference is a claim about the stated domain D, not merely about surviving observations",
    "proposed action is a change such as removing a case, changing d, refining p, or weakening acceptance",
    "unavailability of a witness means no obstruction pair was observed or supplied",
    "demonstrated absence means no obstruction exists on the stated D",
    "report refinement may both build and repair; it is not automatically an obstruction-removal action"
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "rel": ["R"],
      "hold": ["ex x,y. R(x,y)"],
      "fail": ["not ex x,y. R(x,y)"]
    }
  },
  "evidence": "Take D={a,b}, p(a)=p(b)=0, d(a)=0, d(b)=1. The finite observation witnesses the obstruction pair (a,b), matching the finite-model check where R is present and its negation fails. If the proposed action 'remove obstruction' deletes b, the new observation domain D'={a} has no witnessed obstruction; that is a changed domain and a lost witness, not a mathematical inference that D had no obstruction or that the original task was repaired. Conversely, if no pair has yet been observed, the status is only unavailability of a witness, not demonstrated absence, so 'otherwise build structure' is not licensed by the observation. A report refinement p' with p'(a)!=p'(b) could eliminate the obstruction on the original D and may both build and repair, so the split into two primitive rules is not forced. The wire can present Demand/Report/Result sorts, and Glyph/Inscription colour assignments do not decide these statuses; the hidden rule is treating deletion, changed demand, or weakened acceptance as if it left D and the witness requirement unchanged.",
  "kind": "counterexample",
  "next_attack": "After any case removal, changed demand, or weakened acceptance, is the protected readout reporting demonstrated absence on the original D or merely unavailability of the exact obstruction witness (a,b), and which domain and report map are retained?",
  "statement": "The colour trichotomy for Q1 is not justified: Glyph is not shown to be a colour, Inscription is not shown to be a derived list colour, and the wire can present Demand/Report/Result sorts only if it retains witness status; 'remove obstruction; otherwise, build structure' is not established as two primitive rules because deleting a case or losing a witness can make the failure vanish without solving the original task on D."
}