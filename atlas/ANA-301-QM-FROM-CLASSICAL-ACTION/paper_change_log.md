## 2027-01-01 · Multidimensional obstruction extension (Research Walk 001)

New §3.3 and claims CAW-17–CAW-22 apply the audited results of Research Walk 001 (Gemini multidimensional rigidity walk, 2027-01-01) to this paper. The two short-time coefficients of Theorem 3.1 now have their general $d$-dimensional form (CAW-17); the second obstruction is indefinite on biharmonic potentials, two-coefficient local rigidity fails in every $d\ge2$ by the explicit rational counterexample $V_{G1}$ (CAW-19), and rigidity is proved for harmonic potentials in every dimension (CAW-21) and for polynomial potentials in every dimension by ball integration (CAW-20). The reported two-dimensional classification and its sixth-order closure are registered as **reported/open**, not proved (CAW-22); general local rigidity for $d\ge3$ is open.

Evidence added with this entry: `lean4/MultidimObstruction.lean` (new Lean 4.35.0 core-only package in `lean4/`, `lake build` passes, axioms within $\{propext, Classical.choice, Quot.sound\}$) proving the finite polynomial core over $\mathbb Q$ (CAW-18, and the G2 part of CAW-19), and `code/verify_multidim_obstruction.py` (exact SymPy, all checks pass). TFQM registers the same results as TFQM-91/TFQM-92; ANA-200 was reviewed and has no applicable content. The reusable methods (EIMC operad, polarization, ball integration) and antibodies are collected in `experiments/multidim_obstruction_methods/`.

# Change log for *When does classical action give an exact quantum wave?*

## 20 November 2026 · Reviewed manuscript 0.3

Section 1.1 identifies the position-dependent transported prefactor and the single tested ray per source as the distinguishing terms of the converse. It compares the result with Semiz–Düztaş, Makri–Miller and de Gosson–Hiley. Priority remains open. Section 5.1 now derives the distance minimized over global phase and labels the fixed-phase figure. [Manuscript](paper.md)

The supplement reproduces the reviewer’s full 27-result receipt against all seven original input hashes. Its edition ZIP preserves repository paths for the paper, Rust crate and fixtures, Lean source dependencies and verification records. The archive records the exact source commit and per-file digests. The Rust snapshot supplied for review is identified separately. [Reproduction instructions](TEST_READY.md)

## 20 November 2026 · Full manuscript 0.2

Consolidated the TFQM Rust import in the Omega workspace crate and preserved its original Cargo manifest alongside Omega’s active manifest. The paper now includes a copy of the complete crate with its own Cargo lockfile. Both copies use the original DAG fixtures. [Paper crate](code/rust/Cargo.toml) · [Replay instructions](TEST_READY.md)

The local quartic result now sits inside a classification theorem. For stationary real $C^4$ potentials on a line, regular direct branches with flat initial momentum weight are exact for every source at short times precisely for potentials of degree at most two. The second coefficient excludes a genuine cubic. The introduction positions this result against Semiz and Düztaş’s time-only prefactor theorem. [Theorem 3.1](paper.md#point-source-classification)

The Gaussian preparation now has a sharp initial Hilbert-norm error rate, a full overlap formula and a two-panel figure. The box and step arguments retain their source-measure and interface terms. The appendix gives an independent endpoint-action computation of the new coefficients. [Gaussian comparison](paper.md#gaussian-error) · [Endpoint calculation](paper.md#endpoint-check)

Added a reader’s guide, a machine-readable counterpart to the claim ledger and executable reproduction instructions. CAW-01 through CAW-12 keep their earlier meanings. CAW-13 through CAW-16 identify the classification, short-time coefficients, norm estimate and Gaussian benchmark. The full edition adds a 15-quantity symbolic receipt alongside the earlier 103-test Rust receipt. [Structured claims](paper_claim_ledger.yaml) · [Reproduction](TEST_READY.md)

## 20 November 2026 · First standalone Omega manuscript

Jeremy H. Carroll · Working draft 0.1

| Area | Change in this draft | Reason and evidence |
| --- | --- | --- |
| Research question | Formulated exactness for a smooth branch, for a finite sum, and for the evolution of every initial state. | A Gaussian prepared state and a point-source kernel license different inferences from the published Lemma 3.1 and Theorem 3.2. [Scope of the claim](paper.md#the-claim-under-examination) |
| Existing results | Reused the branch residual, normalized Gaussian example, finite cancellation and finite Fisher variation. Extended the earlier one-dimensional normalization argument to every $d\ge1$ using Plancherel. | The prior algebra and comments are credited. The whole-space result has explicit integrability and global harmonicity terms. [Claim ledger](paper_claim_ledger.md) |
| Point source | Added a quartic example in the original coordinates. The central ray gives residual per unit wave $3\lambda\hbar^2t^2/(10m^2)$. A fixed smooth momentum weight cannot cancel it on an interval. | The manuscript uses the initial-momentum flow. An independent calculation uses the mixed endpoint derivative of the stationary action. [Proof](paper.md#a-point-source-in-a-quartic-potential) · [Rust check](../../../../code/rust/src/classical_action_wave/tests/quartic_point_source.rs) |
| Example 3.7 | Retained the earlier reflection-sign correction. Distinguished the two-point coefficient $2/L$ from the one-mode normalization $\sqrt{2/L}$ and proved the strong initial limit and composition law for the corrected box kernel. | At $L=8$ the printed coefficient used once doubles the sine input. The continuum proof uses the odd extension and the normalized sine basis. [Box calculation](paper.md#the-box-as-a-propagator) |
| Example 3.8 | Corrected the earlier notes’ assessment of the final displayed wave. Its printed transmitted phase omits $-V_\infty t$. Reconstructed wave, derivative and current matching at common total energy. | Direct substitution on the right gives residual $-V_\infty\psi_T$ even before testing the interface. This defect is independent of the printed density equations. [Step calculation](paper.md#a-common-energy-at-the-potential-step) |
| Evidence | Reconciled the Rust crate against the pinned TFQM tree. Preserved the upstream implementation, tests, contracts and archived build hook. Adapted the Cargo manifest for Omega. Added five boundary checks and one quartic coefficient check under Rust. | The first scoped replay passed 102 tests. Replaying the same release command with the quartic check passed 103. Existing Lean results were traced to their source and import hashes. [Run receipt](../../../../dag/derivations/integration/tfqm/classical_action_wave_boundary_replay.json) |
| Provenance | Established the new manuscript, claim ledger and source map alongside the earlier notes and the publisher PDF. | The map identifies both repositories, the registered DAG entries, their receipts and the primary sources. [Source map](source_map.yaml) |

The original experiment notes remain the historical record of the earlier argument. The [paper](paper.md) and its [ledger](paper_claim_ledger.md) carry this version’s corrections. The general propagator question and the fixed-energy mapping remain open.
