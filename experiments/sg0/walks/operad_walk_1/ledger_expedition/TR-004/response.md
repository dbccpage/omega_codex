{
  "assumptions": [
    "Comparison domain X={x,y}.",
    "Report p maps x and y to 'R0'; demand d maps x to 'D0' and y to 'D1'.",
    "A witnessed obstruction is a pair (u,v) with p(u)=p(v) and d(u)!=d(v).",
    "Demonstrated absence of obstruction means no such pair exists in the stated comparison domain; unavailability of a witness means no such pair appears in the submitted observation only.",
    "A shared middle term must be typed by both the report side and the demand side.",
    "The nullary meta-operad-verifier and arity-5 omega-old-man-red-team are schema-stress objects; no listed checker name supplies either type."
  ],
  "check": {
    "kind": "factorization",
    "payload": {
      "reports": {
        "x": "R0",
        "y": "R0"
      },
      "readouts": {
        "x": "D0",
        "y": "D1"
      }
    }
  },
  "evidence": "Finite observation: this factorization payload exhibits one witnessed obstruction, x,y, since p(x)=p(y)='R0' while d(x)='D0' != 'D1'=d(y). It is a failed graft: there is no shared middle term between report 'R0' and the incompatible demand readouts 'D0'/'D1'; only the input names are shared. Removing y changes the comparison domain to {x}, so the submitted table has no witness, but that is unavailability in a reduced observation, not demonstrated absence of obstruction on the original domain. Changing d to constant 'D0' also removes the pair while abandoning the original demand; refining p to split x,y can both build and repair in the same act, so 'remove obstruction' and 'build structure' are not disjoint primitive rules. Mathematical inference: from 'no obstruction pair in the submitted table' one cannot infer 'no obstruction pair exists on the original comparison domain'; the 'otherwise' branch therefore consumes a hidden domain/acceptance rule. Proposed action, rejected as unverified: drop y, rewrite d, or declare a nullary meta-operad-verifier/arity-5 omega-old-man-red-team; none restores the lost witness or supplies a typed shared middle term. Schema stress: the supplied checker set has all (n=1..3), fin (n=1..8), and named-input factorization/compose/rewrite/wire/antibody; it has no 0-ary verifier checker and no arity-5 red-team checker, so the nullary/arity-5 claim needs a bounded revision or explicit typing before it can be checked.",
  "kind": "counterexample",
  "next_attack": "Give the typed input/output pair and shared middle term that certifies 'demonstrated absence of obstruction' on the original domain after any report refinement or demand change; if no such term exists, which hidden rule licenses the 'otherwise' branch?",
  "statement": "'Remove obstruction; otherwise, build structure' is not a two-primitive-rule basis: its 'otherwise' branch hides a domain/acceptance rule that conflates unavailability of a witness with demonstrated absence of obstruction, and the nullary/arity-5 schema stress provides no verifier or red-team type that discharges that rule."
}