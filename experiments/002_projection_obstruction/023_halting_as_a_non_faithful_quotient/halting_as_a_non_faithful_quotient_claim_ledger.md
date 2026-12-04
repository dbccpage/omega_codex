# PO-023 — Halting as a Non-Faithful Quotient — Claim Ledger

**Paper Key:** `002_projection_obstruction/023_halting_as_a_non_faithful_quotient`  

**Paper identity:** `PO-023`
**Version:** `v0.1.0`
**Status:** research draft
**AuthorityEffect:** `None`

## Claim matrix

| ID | Claim | Class | Evidence now | Required discharge |
| --- | --- | --- | --- | --- |
| PO23-C1 | Equality under a binary observation induces an equivalence relation | ELEMENTARY THEOREM | Definition and paper argument | Lean proof |
| PO23-C2 | Completed and refused finite behaviors may share `stopped = true` | CONSTRUCTED COUNTERMODEL TARGET | §3.1 | Typed fixtures and Lean proof |
| PO23-C3 | Productive and cyclic behaviors may share `stopped = false` | CONSTRUCTED COUNTERMODEL TARGET | §3.2 | Compatible-trace and cycle witnesses |
| PO23-C4 | The operational target does not factor through the stop bit for either pair | PAPER THEOREM | Fiber-collision proofs | Lean factorization obstruction |
| PO23-C5 | No binary projection carries a realized three-valued target | PAPER PROOF SKETCH | Pigeonhole argument | Finite Lean proof |
| PO23-C6 | FPC simulates bounded Turing runs | OPEN IMPORT FROM PO-022 | No implementation | Bounded adapter and induction |
| PO23-C7 | Classical undecidability transports under universal simulation and self-encoding | OPEN TRANSPORT THEOREM | Expected, not proved | Exact hypotheses and proof |
| PO23-C8 | Typed outcomes improve a practical system over a stop bit | OPEN EMPIRICAL CLAIM | No benchmark | Equal-budget benchmark |
| PO23-C9 | Silicon can replay the four-fixture collision | OPEN ENGINEERING CLAIM | Design only | Hardware build and receipt parity |
| PO23-C10 | The application is novel | OPEN NOVELTY CLAIM | No systematic audit | Prior-art ledger |

## Required negative tests

- A long finite trace must not be labeled `Productive` without compatible
  extension evidence.
- A repeated digest must not be labeled `Cyclic` unless complete represented
  state and transition identity repeat.
- Refusal must not be relabeled successful completion.
- Budget exhaustion must not be relabeled impossibility.
- Awaiting authority must not be relabeled divergence.
- A receipt or signature must not be accepted as semantic verification without
  replay.

## Refused upgrades

- No halting decider.
- No contradiction of Turing's theorem.
- No super-Turing hardware claim.
- No claim that every non-halting behavior is finitely classifiable.
- No categorical functor-faithfulness claim.
- No ontology or authority effect.
