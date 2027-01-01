{
  "assumptions": [
    "X is the stated comparison domain; p is a fixed report; d is a fixed demand.",
    "O(x,y) := (p(x)=p(y)) and (d(x)!=d(y)) on X×X.",
    "Witnessed obstruction = ex x. ex y. O(x,y); demonstrated absence = not ex x. ex y. O(x,y); unavailable = neither status certified.",
    "“Otherwise” is evaluated against the original (X,p,d), not a post-refinement (X',p',d').",
    "R and W are relations on the same comparison domain.",
    "Classical/constructive comparison uses R⊆W = all z. (R(z)->W(z)) and no R\\.W = not ex z. (R(z) and not W(z))."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "pred": {
        "Observed": [0],
        "Obstructed": [1]
      },
      "hold": [
        "not ex x. (Observed(x) and Obstructed(x))",
        "ex x. Obstructed(x)",
        "ex x. Observed(x)"
      ],
      "fail": [
        "not ex x. Obstructed(x)"
      ]
    }
  },
  "evidence": "Verdict: the two-rule sufficiency claim fails as stated. The checked finite model has domain {0,1}, Observed={0}, Obstructed={1}; it satisfies ¬∃x(Observed(x)∧Obstructed(x)) while satisfying ∃x Obstructed(x). So a finite observation scan over Observed yields no witnessed obstruction while a global obstruction exists. If “otherwise” fires on no observed witness, it builds in the presence of obstruction; if it fires only on global absence, it requires a decision/certificate rule. This exposes a hidden guard primitive. R1 already contains witness production plus removal/repair; R2 contains building plus acceptance. Selection belongs to the guard; stopping is an additional control rule if accept/reject is not folded into the guard; preservation is an invariant, not a third transform rule, but cannot be omitted. Minimal inventory: two transformations (repair, build) plus at least one three-valued guard/dispatch {witnessed, certified-absent, unavailable-with-stop}, with a preservation record of the original (X,p,d,witness). If E:=∃(x,y)O is decidable, the guard may be total; if not, unavailable must not be converted into build. A refinement p→p' that separates p-values can remove the obstruction without changing d, and accepting on p' loses the original witness (x,y) with p(x)=p(y), d(x)≠d(y); that is a lost witness, not a solution. Classically, R⊆W is equivalent to ¬∃z(R(z)∧¬W(z)). Constructively, R⊆W implies ¬∃z(R(z)∧¬W(z)), but the converse generally requires stability of W-membership, ¬¬W(z)→W(z), or decidability/finiteness of W; absence of R\\.W alone is not a positive inclusion witness. Therefore the “otherwise” comparison additionally needs decidability/stability of obstruction existence, or an explicit negative certificate, plus stability of witness status under refinement. Strongest rival account: two transformations plus a total O-decider and a middle typed by (X,p,d,witness-status). It survives only by paying the hidden guard/certificate primitive; as a pure two-rule account it does not.",
  "kind": "counterexample",
  "next_attack": "Which rule produces the guard’s negative certificate ¬∃(x,y)∈X² O(x,y) for the original (X,p,d), and how does the shared middle record that certificate together with the original witness so that a later refinement cannot erase it?",
  "statement": "No interpretation of “remove obstruction; otherwise build” saves a pure two-rule account: either “otherwise” uses unavailable-witness status and build is unsound, or it hides a third witness/certificate dispatch-and-stop primitive, while preservation of the original (X,p,d,witness) remains a necessary invariant."
}