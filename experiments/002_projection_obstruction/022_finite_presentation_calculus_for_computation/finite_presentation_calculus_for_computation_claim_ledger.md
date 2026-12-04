# PO-022 — Finite Presentation Calculus for Computation — Claim Ledger

**Paper Key:** `002_projection_obstruction/022_finite_presentation_calculus_for_computation`  

**Paper identity:** `PO-022`
**Version:** `v0.1.0`
**Status:** research draft
**AuthorityEffect:** `None`

## Claim matrix

| ID | Claim | Class | Evidence now | Required discharge |
| --- | --- | --- | --- | --- |
| PO22-C1 | An FPC machine is the declared tuple in §2.2 | DEFINITION | Manuscript | Schema and type tests |
| PO22-C2 | Quiescence, absorption, awaiting, exhaustion, refusal, and completion are distinct constructors or predicates | DEFINITION | Manuscript | Lean datatype plus exclusivity theorems |
| PO22-C3 | Productivity requires a prefix-compatible family, not unrelated traces of every length | DEFINITION / COUNTEREXAMPLE TARGET | Manuscript argument | Lean definitions and empty-family countermodel |
| PO22-C4 | A presentation is sufficient for \(F\) exactly when \(F\) is fiber-constant | IMPORTED STANDARD RESULT | PO-016, corrected to `im(p)` or surjective `p` | Lean factorization theorem with exact codomain |
| PO22-C5 | Exactly two observed classes can be encoded by two marks | ELEMENTARY TARGET | §4 | Finite Lean theorem; no Shannon upgrade |
| PO22-C6 | A bounded Turing run can be represented by FPC | OPEN THEOREM | Construction plan only | Interpreter, induction proof, exhaustive mirror |
| PO22-C7 | A universal simulation transports a diagonal obstruction under named hypotheses | OPEN THEOREM | No proof | Exact encoding and preservation theorem |
| PO22-C8 | DDA role and FPC disposition form separate axes | DESIGN CLAIM | Existing DDA types plus manuscript | Typed product and counterexamples |
| PO22-C9 | Existing AutoP can target FPC | OPEN ENGINEERING CLAIM | Estate inventory only | Versioned adapter and preservation tests |
| PO22-C10 | FPC can be realized on a microcontroller or FPGA | OPEN ENGINEERING CLAIM | Architecture sketch only | Reproducible build and trace parity |
| PO22-C11 | The integrated calculus is novel | OPEN NOVELTY CLAIM | No systematic audit | Prior-art ledger and equal-budget benchmark |

## Imported structure ledger

| Import | Why it is imported |
| --- | --- |
| Finite canonical serialization | Needed to identify stage and receipt bytes |
| Event grammar | Events do not arise from state alone |
| Guards and scheduler | Enabledness and next-step order are policy |
| Cost model and budgets | Resource comparison has no canonical units |
| Protected question family | Adequacy is target-relative |
| Terminal policy | A transition system does not select its own terminal semantics |
| Verifier implementation | A receipt cannot verify itself |

## Publication blockers

- FPC-1 through FPC-5 are not yet mechanized.
- No bounded Turing adapter exists.
- No AutoP preservation adapter exists.
- No hardware trace exists.
- No literature-complete novelty audit exists.

No row in this ledger authorizes execution, promotion, or a claim that
computability theory has been overturned.
