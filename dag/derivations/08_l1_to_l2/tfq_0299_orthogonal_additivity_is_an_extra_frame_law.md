# [TFQ-0299] Orthogonal additivity is an extra frame law

> **Stage**: `L1_TO_L2` | **Status**: `GAP`  
> **UUID**: `65d3c091-46e3-5ddd-b05d-09cecdab4f99`  
> **Parent Derivation**: [TFQ-0298](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/dag/derivations/09_finite_hilbert/tfq_0298_bra_ket_section_remains_non_canonical.md)

---

## 1. Abstract & Formal Statement

Orthogonal additivity is an import. In qm_020_born_normalization_and_conditional_hilbert_lift.md the section labeled Theorem 6 lists it among the representation assumptions that l1 sector additivity does not supply: additivity over orthogonal sectors, and a projection or frame function if a Gleason route is invoked. The finite obligation is to keep l1 additivity on one declared sector basis distinct from additivity across every orthogonal decomposition. qm_122_finite_hilbert_boundary_from_primitive_difference.md records a weak unit-effect contract on which two pairings share the total and still disagree.

### Governing Obligation
Import orthogonal frame additivity separately from additivity on one fixed sector basis.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `orthogonality relation: assumption`
- **Admitted**: `projection measures / frames: assumption`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> No derivation of orthogonality from the l1 carrier. H013 headers say Candidate only.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.l1_gap_u1_inner_product_orthogonal_additivity_and_isometric_dynamics_countermodels`](../../../lean4/DerivationDagQMClosure.lean)
- [`lean4/quantum_mechanics/FiniteQM.lean`](../../../lean4/FiniteQM.lean)
- [`lean4/quantum_mechanics/H013BornPairingBoundary.lean::quartic_rival`](../../../fm/lean/Sciences/Physics/Quantum/BornPairingBoundary.lean)
- [`lean4/quantum_mechanics/H013FrameAdditivity.lean`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/FrameAdditivity.lean)
- [`lean4/quantum_mechanics/H013SameContract.lean::two_effect_rules_share_unit_total_and_disagree`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/HilbertWalkSameContract.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `external:sha256:ae888a69f68011cf2bdbe26b173cbe6cf818f2a9c044b25aa7b39f5592b688c5`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness`

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0300](tfq_0300_descent_compatible_maps_stay_row_sparse.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Atlas Lineage**: `F001`, `F001.S000`, `F001.S000:001_from_primitive_difference_to_quantum_mechanics`
- **Primary Source Paths**:
  - `external:sha256:ddbf8bad986fa5587b534c0f96f2c4ff370f95cb696c6245df0526d4bad32351`
  - `external:sha256:3429888abb5e68b4f86f2bd9efe085b8dcdc981179166df315b7b6acf23de0b6`
  - `external:sha256:aa96a8bb76ae8bc4e83571f57783f369b645332421db0e1fdd8a7d9cf333aac9`

---

## 6. Multi-Stage PFP & 4-Mission Operad Verification Receipt (`L1-IMP-ORTHOGONAL-ADDITIVITY`)

- **AuthorityEffect**: `None` (`SPK-001`, `pfp-staged.0.3`, `COPP-v2-COMPACT`)
- **DAG Node & Stage**: `L1-IMP-ORTHOGONAL-ADDITIVITY` (`L1_TO_L2` / `IMPORTED_ASSUMPTION`)
- **Mined Operad Family (`M2`)**: `OP-L1-ORTHOGONAL-ADDITIVITY-H013`
- **`P*` Cochain Syndrome (`M1`, $C_4$ with $d_1 d_0 = 0$)**: `tree_potentials = [310, -620, 465]`, `chord_potential = 465`, `holonomy_gamma2 = 620`
- **Finite Shadow Exact Witness (`M4`)**: `quadratic_frame_sum_invariance: 3^2 + 4^2 + 0^2 == 25` ($\text{value} = 25$)
- **Finite Countermodel / Obstruction Witness (`M3/M4`)**: `quartic_frame_additivity_defect: 25^2 - (3^4 + 4^4) = 625 - 337 == 288 != 0 (quartic rule violates orthogonal frame additivity)` ($\text{value} = 288$)
- **Unpaid External Imports Refused from Unconditional Promotion**: `2` (`unconditional_promotion_refused = true`)
- **Lean 4 Theorem Anchor**: `lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.l1_gap_u1_inner_product_orthogonal_additivity_and_isometric_dynamics_countermodels`
- **Sovereign Rust Witness Anchor**: `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness`
- **Verified Model & Gate Receipt**: `deepseek/deepseek-v4.1-flash` | `status = PASS` | `receipt_sha256 = 04701179f228c9ea7571c34505a1c47c6ee05a1643671fa698f2c9d8beea90a1`
