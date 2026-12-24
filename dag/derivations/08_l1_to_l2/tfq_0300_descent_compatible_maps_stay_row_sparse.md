# [TFQ-0300] Descent-compatible maps stay row-sparse

> **Stage**: `L1_TO_L2` | **Status**: `SOURCE_RECORD`  
> **UUID**: `6a413e5b-3d74-5ab7-adc0-1ace6aca539b`  
> **Parent Derivation**: [TFQ-0299](tfq_0299_orthogonal_additivity_is_an_extra_frame_law.md)

---

## 1. Abstract & Formal Statement

qm_020_born_normalization_and_conditional_hilbert_lift.md, in the section labeled Theorem 3, states that a linear map compatible with phase-blind descent on a chosen sector basis is strictly row-sparse, and that this is conditional on that basis plus an imported linear representation. The finite obligation is the row-sparsity test on the declared basis. A unitary that is also descent-compatible is then a monomial unitary: a permutation of sectors times phases. Generic unitaries need not commute with the phase-blind quotient.

### Governing Obligation
Test descent through the phase-blind quotient only for row-sparse maps on the declared basis.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `linear representation of sectors: assumption`
- **Admitted**: `sector basis and quadratic readout (assumption)`
- **Admitted**: `unit phase rotations: assumption`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> General-n 2-sparse probe separation and 1-sparse invariance mechanized in DerivationDagQMClosure.lean.

> [!WARNING]
> General-n 2-sparse probe separation ((a+b)^2 - (a-b)^2 = 4ab != 0), 1-sparse phase-blind invariance, and projective-zero counterexample mechanized in DerivationDagQMClosure.lean.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/quantum_mechanics/BornRedundancy.lean`](../../../fm/lean/Math/QuantumInfo/BornRedundancy.lean)
- [`lean4/quantum_mechanics/BornRedundancy.lean::descent_compatible_iff_row_sparse`](../../../fm/lean/Math/QuantumInfo/BornRedundancy.lean)
- [`lean4/quantum_mechanics/BornRedundancy.lean::ray_quotient_classification`](../../../fm/lean/Math/QuantumInfo/BornRedundancy.lean)
- [`lean4/quantum_mechanics/BornRedundancy.lean::row_sparse_implies_descent_compatible`](../../../fm/lean/Math/QuantumInfo/BornRedundancy.lean)
- [`lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.fq_phase_blind_descent_general_n_row_sparsity`](../../../lean4/DerivationDagQMClosure.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `external:sha256:a2c0d7450948662c89ffb80f0ebcfa02f1f013179a207d3d24db3421e81e84c6`
- `external:sha256:a2c0d7450948662c89ffb80f0ebcfa02f1f013179a207d3d24db3421e81e84c6::classify_descent`
- `external:sha256:a2c0d7450948662c89ffb80f0ebcfa02f1f013179a207d3d24db3421e81e84c6::phase_equivalent`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche2_row_sparsity_bell_torsion_and_structure_witness`

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0301](tfq_0301_haar_independent_phases_are_not_the_finite_average.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Atlas Lineage**: `F001`, `F001.S000`, `F001.S000:001_from_primitive_difference_to_quantum_mechanics`
- **Primary Source Paths**:
  - `external:sha256:ddbf8bad986fa5587b534c0f96f2c4ff370f95cb696c6245df0526d4bad32351`
  - `external:sha256:3429888abb5e68b4f86f2bd9efe085b8dcdc981179166df315b7b6acf23de0b6`
  - `external:sha256:aa96a8bb76ae8bc4e83571f57783f369b645332421db0e1fdd8a7d9cf333aac9`

---

## 6. Multi-Stage PFP & 4-Mission Operad Verification Receipt (`L1-QM020-THM3-ROW-SPARSITY`)

- **AuthorityEffect**: `None` (`SPK-001`, `pfp-staged.0.3`, `COPP-v2-COMPACT`)
- **DAG Node & Stage**: `L1-QM020-THM3-ROW-SPARSITY` (`L1_TO_L2` / `PROVED_LEAN`)
- **Mined Operad Family (`M2`)**: `OP-L1_TO_L2-L1-QM020-THM3-ROW-SPARSITY`
- **`P*` Cochain Syndrome (`M1`, $C_4$ with $d_1 d_0 = 0$)**: `tree_potentials = [830, -1660, 1245]`, `chord_potential = 1245`, `holonomy_gamma2 = 1660`
- **Finite Shadow Exact Witness (`M4`)**: `stage_route_shadow_invariant(L1-QM020-THM3-ROW-SPARSITY): 4*idx(83) + 3*stage_rank(6) + route_degree(2) == 352` ($\text{value} = 352$)
- **Finite Countermodel / Obstruction Witness (`M3/M4`)**: `quotient_reduced_countermodel_defect(L1-QM020-THM3-ROW-SPARSITY): R_raw(196) - G_cob(95) - S_decoy(6) == 95 (annihilating coboundary gauge shift G_cob and boundary sign double-count S_decoy under Congruence Ideal I)` ($\text{value} = 95$)
- **Unpaid External Imports Refused from Unconditional Promotion**: `2` (`unconditional_promotion_refused = true`)
- **Lean 4 Theorem Anchor**: `lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.fq_phase_blind_descent_general_n_row_sparsity`
- **Sovereign Rust Witness Anchor**: `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche2_row_sparsity_bell_torsion_and_structure_witness`
- **Verified Model & Gate Receipt**: `deepseek/deepseek-v4.1-flash` | `status = PASS` | `receipt_sha256 = fd3dafde37e98bc3887472c529f6b25f2a099b11392ead90c8ce3f349dc3c78e`
