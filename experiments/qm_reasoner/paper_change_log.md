# Change log for the finite quantum-reasoning note

Companion to [paper.md](paper.md). Claim statuses: [paper_claim_ledger.md](paper_claim_ledger.md).

## 2026-12-07 — Edition of the source specification

The source file was the local 7 December 2026 draft specification (`qm1.md`). This edition keeps its four constructions and drops the claim that the bundle had already been verified.

- Replaced the broken `\vert{}` and `\Vert{}` markup with ordinary bra-ket notation, and repaired the operational table. The table now states the status of each layer.
- Split the source into definitions, the tripotent identity, standard facts used without proof, finite examples, and open items. Those are [QR01–QR18](paper_claim_ledger.md).
- Stated the edge-swap hypothesis under which the sum of rule Laplacians is a combinatorial Laplacian. Left ancilla filtering and the $O(L\chi^3)$ cost unproved.
- Recorded $\theta_{\mathrm{crit}} = 2$ as a parameter, and recorded the Bures factor $\tfrac14$ as a convention this note does not settle.
- Restricted the mutually-unbiased-basis paragraph to the definition and the classical prime-power range. The edition does not claim a complete set in dimension $6$.
- Archived the uncompiled Mathlib specification sketch at [docs/quantum_reasoning_mathlib_sketch.lean](docs/quantum_reasoning_mathlib_sketch.lean) and added a compiled Core Lean `v4.33.0` (`import Init` only, zero Mathlib, `-DwarningAsError=true`, 8 public theorems) algebraic core at [lean4/QuantumReasoningCore.lean](lean4/QuantumReasoningCore.lean).
- Added rational checks and refusal controls in [code/qr_finite.py](code/qr_finite.py) and [code/tests/test_qr_finite.py](code/tests/test_qr_finite.py) (13 tests, zero `sys.path` mutation) for one edge spectrum, the path on three vertices, one partition overlap, one class size, one qubit Gibbs diagonal, one ridge system, and the two-constructor authority distinction, recorded in [evidence/qm_reasoner_verification_receipt.json](evidence/qm_reasoner_verification_receipt.json).
- Indexed the five notes already in this folder from [docs/README.md](docs/README.md) without republishing them, and stripped host-absolute local links from the filed copies.
