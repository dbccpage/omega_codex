# External research source review

This intake compares Gororoba and Formal Conjectures with Omega's algebra, quantum, GRH and computation work. [Source paths, pinned revisions and SHA-256 hashes](sources.json) identify the downloaded files. Source documents retain their upstream wording and status labels. No source proofs or computational results were replayed here.

## Gororoba

The [project overview](gororoba/README.md) describes a Rust computational physics workspace with Cayley–Dickson algebra, numerical simulation and a Rocq proof inventory. The repository is GPL-2.0, with the [license](gororoba/LICENSE) included. Its generated exports identify a separate canonical database as their source of truth.

- The [sedenion zero-divisor survey](gororoba/docs/external_sources/SEDENION_ZD_EXPERIMENTAL.md) identifies Reggiani and Moreno, records finite calculations, and explicitly distinguishes those from the geometric statements it has not replicated. It also records a five-versus-six distance discrepancy. Compare the multiplication conventions and the exact set counted with Omega's finite algebra results before drawing a correspondence.
- [Inverse Cayley–Dickson formalism](gororoba/docs/external_sources/INVERSE_CD_FORMALISM.md) labels its mathematical claims unverified. It supplies questions for reconstruction and source tracing.
- The [32-dimensional evidence note](gororoba/docs/reports/POST_RC1_32D_EVIDENCE_NOTE.md) describes numerical backend parity and fixes. Its physical interpretations require their own data and model checks.
- The [theorem inventory](gororoba/docs/THEOREMS.md), [Rocq gate evidence](gororoba/docs/engineering/rocq-proof-gate-evidence-2026_08_01.md), [research epistemics](gororoba/docs/engineering/research_epistemics.md), and [claim adjudication](gororoba/docs/engineering/claim-family-evidence-adjudication.md) offer material for comparing proof custody and evidence labels with Omega's receipts. The Rocq gate note records an unresolved link between the gate and canonical theorem rows.

## Formal Conjectures

[Formal Conjectures](formal_conjectures/README.md) primarily collects Lean statements of conjectures using Mathlib. The pinned [toolchain](formal_conjectures/lean-toolchain) is Lean 4.33.1. The upstream [proof guidance](formal_conjectures/PROOFS.md) explains that `sorry` can compile and that external `formal_proof` annotations point to proofs maintained elsewhere. Its `FormalConjecturesForMathlib` directory has a separate complete-proof standard. Included sources carry the [Apache 2.0 license](formal_conjectures/LICENSE).

- [MUB problem 13](formal_conjectures/FormalConjectures/OpenQuantumProblems/13.lean) defines the maximum MUB count and contains a proof for dimension two. Its dimension-six upper-five statement uses `sorry` with a link to an external Lean proof. Its dimension-six value is marked open, with discussion of the computer-assisted preprint. These different evidence statuses are relevant to Omega's MUB ledger.
- [Riemann hypothesis and GRH](formal_conjectures/FormalConjectures/Millennium/RiemannHypothesis.lean) states RH and primitive-character GRH with `sorry` and external proof references. Its GRH quantifiers and treatment of trivial zeros give a concrete comparison target for the mirror construction. The cited external proof was not independently checked.
- [P versus NP](formal_conjectures/FormalConjectures/Millennium/PvsNP.lean) states `P ≠ NP` as an open theorem with `sorry`. The [complexity definitions](formal_conjectures/FormalConjecturesForMathlib/Computability/Complexity.lean) provide a starting point for comparing machine and cost terms with Omega's computation archive.
- The quantum collection also includes [catalytic majorization](formal_conjectures/FormalConjectures/OpenQuantumProblems/4.lean), [SIC-POVMs](formal_conjectures/FormalConjectures/OpenQuantumProblems/23.lean), and [absolutely maximally entangled states](formal_conjectures/FormalConjectures/OpenQuantumProblems/35.lean). These offer explicit definitions for comparison with finite quantum observables and state constructions. Individual declarations have different proof statuses.

Both upstream projects should be consulted at the pinned revisions for dependencies, exact statements, current status and any updates. These files are research references rather than imported Omega theorems.
