# Change log for *When does classical action give an exact quantum wave?*

## 20 November 2026 · First standalone Omega manuscript

Jeremy H. Carroll · Working draft 0.1

| Area | Change in this draft | Reason and evidence |
| --- | --- | --- |
| Research question | Formulated exactness for a smooth branch, for a finite sum, and for the evolution of every initial state. | A Gaussian prepared state and a point-source kernel license different inferences from the published Lemma 3.1 and Theorem 3.2. [Scope of the claim](paper.md#the-claim-under-examination) |
| Existing results | Reused the branch residual, normalized Gaussian example, finite cancellation and finite Fisher variation. Extended the earlier one-dimensional normalization argument to every $d\ge1$ using Plancherel. | The prior algebra and comments are credited. The whole-space result has explicit integrability and global harmonicity terms. [Claim ledger](paper_claim_ledger.md) |
| Point source | Added a quartic example in the original coordinates. The central ray gives residual per unit wave $3\lambda\hbar^2t^2/(10m^2)$. A fixed smooth momentum weight cannot cancel it on an interval. | The manuscript uses the initial-momentum flow. An independent calculation uses the mixed endpoint derivative of the stationary action. [Proof](paper.md#a-point-source-in-a-quartic-potential) · [Rust check](../../code/rust/src/classical_action_wave/tests/quartic_point_source.rs) |
| Example 3.7 | Retained the earlier reflection-sign correction. Distinguished the two-point coefficient $2/L$ from the one-mode normalization $\sqrt{2/L}$ and proved the strong initial limit and composition law for the corrected box kernel. | At $L=8$ the printed coefficient used once doubles the sine input. The continuum proof uses the odd extension and the normalized sine basis. [Box calculation](paper.md#the-box-as-a-propagator) |
| Example 3.8 | Corrected the earlier notes’ assessment of the final displayed wave. Its printed transmitted phase omits $-V_\infty t$. Reconstructed wave, derivative and current matching at common total energy. | Direct substitution on the right gives residual $-V_\infty\psi_T$ even before testing the interface. This defect is independent of the printed density equations. [Step calculation](paper.md#a-common-energy-at-the-potential-step) |
| Evidence | Reconciled the Rust crate against the pinned TFQM tree. Preserved the upstream implementation, tests, contracts and archived build hook. Adapted the Cargo manifest for Omega. Added five boundary checks and one quartic coefficient check under Rust. | The first scoped replay passed 102 tests. Replaying the same release command with the quartic check passed 103. Existing Lean results were traced to their source and import hashes. [Run receipt](../../dag/derivations/integration/tfqm/classical_action_wave_boundary_replay.json) |
| Provenance | Established the new manuscript, claim ledger and source map alongside the earlier notes and the publisher PDF. | The map identifies both repositories, the registered DAG entries, their receipts and the primary sources. [Source map](source_map.yaml) |

The original experiment notes remain the historical record of the earlier argument. The [paper](paper.md) and its [ledger](paper_claim_ledger.md) carry this version’s corrections. The general propagator question and the fixed-energy mapping remain open.
