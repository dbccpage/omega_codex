# [TFQ-0248] Finite history decoherence matrix

> **Stage**: `FINITE_QM_DYNAMICS` | **Status**: `SOURCE_RECORD`  
> **UUID**: `866950d6-70b2-502e-854e-2fd2c1de1496`  
> **Parent Derivation**: [TFQ-0247](tfq_0247_heisenberg_picture_on_a_finite_carrier.md)

---

## 1. Abstract & Formal Statement

QM_043 obliges a finite Gell-Mann and Hartle decoherence matrix on a supplied finite-dimensional carrier. Class operators are products of projections along discrete paths, the diagonal weights are compared with the coherent coarse-graining trace, and the sum rule holds when the real parts of the off-diagonal entries cancel inside the coarse set. Completeness of the history family is a premise, not a derived identity. The status box quarantines continuous path-integral limits, infinite history spaces, and master-equation dissipation.

### Governing Obligation
Check finite history additivity by the off-diagonal residual, and leave continuous path integrals outside the obligation.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `class operators C_j (assumption)`
- **Admitted**: `complex field (assumption)`
- **Admitted**: `declared U(1) 1-cocycle (assumption)`
- **Admitted**: `density operator rho and trace (assumption)`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> No bridge from finite transport to the functional.

> [!WARNING]
> C5 phase-class descent has a Lean obligation only.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- `lean4/DecoherenceFunctionalGram.lean::DecoherenceFunctionalGram.diagNonneg`
- `fm/lean/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.ds_qm021_040_041_043_commutator_heisenberg_global_weight_and_conditioning`
- `fm/lean/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.ds_qm030_032_033_041_043_dynamics_and_heisenberg_duality`
- `fm/lean/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.l1_minkowski_sqrt_decoherence_and_scoped_custody_witness`
- `fm/lean/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.l1_and_ds_imported_assumption_separation_certificates`

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `code/rust/src/qm/campaigns/interference.rs::verify`
- `code/rust/src/qm/dag_witnesses.rs::verify_tranche3_emergence_dynamics_heisenberg_and_qec_witness`
- `code/rust/src/qm/dag_witnesses.rs::verify_tranche13_ds_qm_final_16_second_witness_closure_witness`

---

## 4. Downstream Derivations (Outgoing DAG Links)

*None (Leaf or Terminal derivation in current tree)*

---

## 5. Audit Trail & Primary Source Lineage

- **Atlas Lineage**: `F001.S000`
- **Primary Source Paths**:
  - `external:git-tree:662d50fe40fdbf9e98bc3ae140d0355d3b3a45f5`

---

## 6. Multi-Stage PFP & 4-Mission Operad Verification Receipt (`DS-QM043-DECOHERENCE-FUNCTIONAL-IMPORT`)

- **AuthorityEffect**: `None` (`SPK-001`, `pfp-staged.0.3`, `COPP-v2-COMPACT`)
- **DAG Node & Stage**: `DS-QM043-DECOHERENCE-FUNCTIONAL-IMPORT` (`FINITE_QM_DYNAMICS` / `IMPORTED_ASSUMPTION`)
- **Mined Operad Family (`M2`)**: `OP-DS-DECOHERENCE-GRAM-MATRIX`
- **`P*` Cochain Syndrome (`M1`, $C_4$ with $d_1 d_0 = 0$)**: `tree_potentials = [140, -280, 210]`, `chord_potential = 210`, `holonomy_gamma2 = 280`
- **Finite Shadow Exact Witness (`M4`)**: `decoherence_trace_sum: D_00(9) + D_11(16) == 25 and PSD Cauchy-Schwarz 9*16 - 12^2 == 0` ($\text{value} = 25$)
- **Finite Countermodel / Obstruction Witness (`M3/M4`)**: `incoherent_vs_coherent_off_diagonal_gap: |12 - 0| == 12 (classical transport drops D_01=12)` ($\text{value} = 12$)
- **Unpaid External Imports Refused from Unconditional Promotion**: `3` (`unconditional_promotion_refused = true`)
- **Lean 4 Theorem Anchor**: `lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.l1_and_ds_imported_assumption_separation_certificates`
- **Sovereign Rust Witness Anchor**: `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche10_chsh_tsirelson_pr_box_tier3_uniqueness_edgewise_l1_and_import_boundaries_witness`
- **Verified Model & Gate Receipt**: `deepseek/deepseek-v4.1-flash` | `status = PASS` | `receipt_sha256 = b6a1ff704b2a7ee47da299c45a741807ab092d67e040cae970e6117634c8b0d3`
