{
  "assumptions": [
    "Fixed report p and demand d on a stated comparison domain X.",
    "A witnessed obstruction is an ordered or unordered pair x,y from X with p(x)=p(y) and d(x)!=d(y); d(x)!=d(y) already entails x!=y when d is a function.",
    "A report refinement changes p and can both build structure and repair a witnessed failure.",
    "Deleting a case changes X and loses any witness involving that case; changing d changes the demand; weakening acceptance changes the task.",
    "Unavailability of a witness after reduction is not a demonstrated absence of obstruction over the original X.",
    "For the checker only, n=2, unary predicates P,D,A encode the report value, demand value, and retained-case status respectively; A is auxiliary and not in the source terms."
  ],
  "check": {
    "kind": "all",
    "payload": {
      "n": 2,
      "pred": ["P", "D", "A"],
      "hyp": [
        "ex x. ex y. (x != y and (P(x) <-> P(y)) and not (D(x) <-> D(y)))",
        "not (ex x. ex y. (x != y and A(x) and A(y) and (P(x) <-> P(y)) and not (D(x) <-> D(y))))"
      ],
      "goal": "ex z. not A(z)"
    }
  },
  "evidence": "Finite observation: on X={a,b}, set p(a)=p(b)=0, d(a)=0, d(b)=1. The exact witness is (a,b). Mathematical inference: original-domain obstruction exists. Deleting b yields X'={a}, where no witness exists, but that is only unavailability on a changed domain; it is not demonstrated absence on X. Alternatively, refining p to p' with p'(a)=0 and p'(b)=1 removes the witness while simultaneously counting as building structure and repairing the failure, so 'build structure' already absorbs repair. Changing d(a) or d(b), or weakening acceptance, likewise erases the failure by changing the demand rather than solving it. Proposed action: a protocol may not close a case by deletion, demand change, or weakened acceptance without an independent certificate over the original X; if it allows p-refinement, then 'remove obstruction; otherwise build structure' is not an exclusive or exhaustive two-primitive-rule account. The checker establishes only the n=2 Boolean implication that original-domain obstruction plus retained-domain non-detection forces a removed case; it does not establish satisfiability of the original task, validity on larger domains, or claims about the undefined named systems.",
  "kind": "counterexample",
  "next_attack": "Does the proposal require an independent certificate that no obstruction exists over the original X after any case is removed, or does it accept non-detection on the reduced domain as sufficient closure?",
  "statement": "On a fixed (p,d,X), 'remove obstruction; otherwise, build structure' is not an adequate two-primitive-rule presentation: deleting a case changes X and loses the exact witness, refining p is simultaneously build and repair, and without an original-domain certificate neither reduced-domain non-detection nor a changed demand or acceptance rule distinguishes absence from unavailability."
}