# Change log for the finite quantum-reasoning note

Companion to [paper.md](paper.md). Claim statuses: [paper_claim_ledger.md](paper_claim_ledger.md).

## 2026-12-07 — Edition of the source specification

The source file was `C:\Users\a343o\Downloads\qm1.md`. This edition keeps its four constructions and drops the claim that the bundle had already been verified.

- Replaced the broken `\vert{}` and `\Vert{}` markup with ordinary bra-ket notation, and repaired the operational table. The table now states the status of each layer.
- Split the source into definitions, the tripotent identity, standard facts used without proof, finite examples, and open items. Those are [QR01–QR18](paper_claim_ledger.md).
- Stated the edge-swap hypothesis under which the sum of rule Laplacians is a combinatorial Laplacian. Left ancilla filtering and the $O(L\chi^3)$ cost unproved.
- Recorded $\theta_{\mathrm{crit}} = 2$ as a parameter, and recorded the Bures factor $\tfrac14$ as a convention this note does not settle.
- Restricted the mutually-unbiased-basis paragraph to the definition and the classical prime-power range. The edition does not claim a complete set in dimension $6$.
- Moved the Lean sketch to [lean4/QuantumReasoning.lean](lean4/QuantumReasoning.lean). The file is not a Lake target and was not compiled. The authority theorem's comment now says that it assumes `eff = .none`.
- Added rational checks in [code/qr_finite.py](code/qr_finite.py) for one edge spectrum, the path on three vertices, one partition overlap, one class size, one qubit Gibbs diagonal, one ridge system, and the two-constructor authority distinction.
- Indexed the five notes already in this folder from [docs/README.md](docs/README.md) without republishing them.
