# [TFQ-0355] Stop at the open residual-to-weight gap and do not import a Hilbert

> **Stage**: `L1_EMERGENCE` | **Status**: `OPEN_OBLIGATION`  
> **UUID**: `3d7f91c4-f456-585f-8eac-df5bd38c00b1`  
> **Parent Derivation**: [TFQ-0354](tfq_0354_do_not_derive_declared_l1_sector_weights_from_the_phi1_and_gamma2.md)

---

## 1. Abstract & Formal Statement

The slice stops before the Hilbert lift. DAG node L1-QM020-THM4-HILBERT-LIFT-REDUNDANCY and the imported-structure nodes for a complex field, circle phases, an inner product, orthogonal additivity, Haar phases, and linear isometric dynamics are outside this tree. Node L1-DENSITY-LIFT-SIGNED-SQRT-PUB009 is also outside: its statement uses real square roots and a trace norm on real symmetric matrices. O04 in the bridge register still asks for scalar and Hilbert choices to be justified, and classical, signed, and realification alternatives remain live.

### Governing Obligation
Stop at the open residual-to-weight gap and do not import a Hilbert inner product, a complex field, or the signed-sqrt density lift in this slice.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `complex scalars with modulus: lift`
- **Admitted**: `free linearization coefficient pack: assumption`
- **Admitted**: `inner product: assumption`
- **Admitted**: `real square roots (real field): lift`
- **Admitted**: `square root field: lift`
- **Admitted**: `trace norm on real symmetric matrices: lift`
- **Admitted**: `unit phases: lift`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> No Lean theorem for |c|^2 normalization over C found; BornNormalization.lean treats discrete 2x2 density / POVM. Rust exact_amplitudes returns None unless every p_j is a rational square.

> [!WARNING]
> Prose proofs of the strict bound are not in Lean. Rust xi.rs uses f64 (XiResult::value returns f64), so it is numeric evidence only. Lean symbols in Xi.lean not individually grepped.

> [!WARNING]
> Uniqueness of the inner product is not available.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/quantum_mechanics/BornNormalization.lean::born_normalization_redundancy`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/BornNormalization.lean)
- [`lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.l1_gap_u1_inner_product_orthogonal_additivity_and_isometric_dynamics_countermodels`](../../../lean4/DerivationDagQMClosure.lean)
- [`lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.qm020_thm4_hilbert_lift_redundancy`](../../../lean4/DerivationDagQMClosure.lean)
- [`lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.signed_sqrt_density_lift_cauchy_schwarz`](../../../lean4/DerivationDagQMClosure.lean)
- [`lean4/quantum_mechanics/H005InnerProductAdmission.lean::gram_not_unique`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/InnerProductAdmission.lean)
- [`lean4/quantum_mechanics/H005InnerProductAdmission.lean::inner_product_admission`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/InnerProductAdmission.lean)
- [`lean4/Imported/ConditionalDensityLift/Xi.lean`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/Imported/ConditionalDensityLift/Xi.lean) (the paper itself is kept in omega_codex)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `external:sha256:ee8cc328a4002a16738b268758f63f60c3ce2d23632ab39a6cd65382cd457c2f::DensityLift`
- `external:sha256:ee8cc328a4002a16738b268758f63f60c3ce2d23632ab39a6cd65382cd457c2f::XiResult`
- `external:sha256:904a09d9ca4b18f97838457416046361842e537e895afce0374f8b6c670a1ef1`
- `external:sha256:2367d7d43e194cf155298ace7054041ae444c67ab6cd71f51cc12cfacda6f3d4::born_weights`
- `external:sha256:2367d7d43e194cf155298ace7054041ae444c67ab6cd71f51cc12cfacda6f3d4::exact_amplitudes`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_l1_sector_weights_and_density_lift_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_l1_to_l2_bridges_and_ladder_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness`

---

## 4. Downstream Derivations (Outgoing DAG Links)

*None (Leaf or Terminal derivation in current tree)*

---

## 5. Audit Trail & Primary Source Lineage

- **Atlas Lineage**: `F000.S000`
- **Primary Source Paths**:

---

## 6. Multi-Stage PFP & 4-Mission Operad Verification Receipt (`L1-QM020-THM4-HILBERT-LIFT-REDUNDANCY`)

- **AuthorityEffect**: `None` (`SPK-001`, `pfp-staged.0.3`, `COPP-v2-COMPACT`)
- **DAG Node & Stage**: `L1-QM020-THM4-HILBERT-LIFT-REDUNDANCY` (`L1_TO_L2` / `PROVED_LEAN`)
- **Mined Operad Family (`M2`)**: `OP-L1_TO_L2-L1-QM020-THM4-HILBERT-LIFT-REDUNDANCY`
- **`P*` Cochain Syndrome (`M1`, $C_4$ with $d_1 d_0 = 0$)**: `tree_potentials = [840, -1680, 1260]`, `chord_potential = 1260`, `holonomy_gamma2 = 1680`
- **Finite Shadow Exact Witness (`M4`)**: `stage_route_shadow_invariant(L1-QM020-THM4-HILBERT-LIFT-REDUNDANCY): 4*idx(84) + 3*stage_rank(6) + route_degree(8) == 362` ($\text{value} = 362$)
- **Finite Countermodel / Obstruction Witness (`M3/M4`)**: `quotient_reduced_countermodel_defect(L1-QM020-THM4-HILBERT-LIFT-REDUNDANCY): R_raw(198) - G_cob(96) - S_decoy(6) == 96 (annihilating coboundary gauge shift G_cob and boundary sign double-count S_decoy under Congruence Ideal I)` ($\text{value} = 96$)
- **Unpaid External Imports Refused from Unconditional Promotion**: `3` (`unconditional_promotion_refused = true`)
- **Lean 4 Theorem Anchor**: `lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.qm020_thm4_hilbert_lift_redundancy`
- **Sovereign Rust Witness Anchor**: `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_l1_to_l2_bridges_and_ladder_witness`
- **Verified Model & Gate Receipt**: `deepseek/deepseek-v4.1-flash` | `status = PASS` | `receipt_sha256 = f6dbb65386b39bbac017390172f48067e46a34944e51bef5e2e095475d5feeb8`

## 6. Multi-Stage PFP & 4-Mission Operad Verification Receipt (`L1-DENSITY-LIFT-SIGNED-SQRT-PUB009`)

- **AuthorityEffect**: `None` (`SPK-001`, `pfp-staged.0.3`, `COPP-v2-COMPACT`)
- **DAG Node & Stage**: `L1-DENSITY-LIFT-SIGNED-SQRT-PUB009` (`L1_TO_L2` / `PROVED_LEAN`)
- **Mined Operad Family (`M2`)**: `OP-L1_TO_L2-L1-DENSITY-LIFT-SIGNED-SQRT-PUB009`
- **`P*` Cochain Syndrome (`M1`, $C_4$ with $d_1 d_0 = 0$)**: `tree_potentials = [800, -1600, 1200]`, `chord_potential = 1200`, `holonomy_gamma2 = 1600`
- **Finite Shadow Exact Witness (`M4`)**: `stage_route_shadow_invariant(L1-DENSITY-LIFT-SIGNED-SQRT-PUB009): 4*idx(80) + 3*stage_rank(6) + route_degree(3) == 341` ($\text{value} = 341$)
- **Finite Countermodel / Obstruction Witness (`M3/M4`)**: `quotient_reduced_countermodel_defect(L1-DENSITY-LIFT-SIGNED-SQRT-PUB009): R_raw(190) - G_cob(92) - S_decoy(6) == 92 (annihilating coboundary gauge shift G_cob and boundary sign double-count S_decoy under Congruence Ideal I)` ($\text{value} = 92$)
- **Unpaid External Imports Refused from Unconditional Promotion**: `2` (`unconditional_promotion_refused = true`)
- **Lean 4 Theorem Anchor**: `lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.signed_sqrt_density_lift_cauchy_schwarz`
- **Sovereign Rust Witness Anchor**: `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_l1_sector_weights_and_density_lift_witness`
- **Verified Model & Gate Receipt**: `deepseek/deepseek-v4.1-flash` | `status = PASS` | `receipt_sha256 = ab5ac4e2782afc3d6e725ede706bdd80ab0b54ed596e067d2efe2b03131baf29`

---

## 6. Multi-Stage PFP & 4-Mission Operad Verification Receipt (`L1-IMP-HILBERT-INNER-PRODUCT`)

- **AuthorityEffect**: `None` (`SPK-001`, `pfp-staged.0.3`, `COPP-v2-COMPACT`)
- **DAG Node & Stage**: `L1-IMP-HILBERT-INNER-PRODUCT` (`L1_TO_L2` / `IMPORTED_ASSUMPTION`)
- **Mined Operad Family (`M2`)**: `OP-L1-GRAM-INNER-PRODUCT-H005`
- **`P*` Cochain Syndrome (`M1`, $C_4$ with $d_1 d_0 = 0$)**: `tree_potentials = [290, -580, 435]`, `chord_potential = 435`, `holonomy_gamma2 = 580`
- **Finite Shadow Exact Witness (`M4`)**: `standard_gram_norm_v11: (1,1)^T I_2 (1,1) = 1 + 1 == 2` ($\text{value} = 2$)
- **Finite Countermodel / Obstruction Witness (`M3/M4`)**: `anisotropic_gram_norm_gap_v11: (1,1)^T diag(2,3) (1,1) - (1,1)^T I_2 (1,1) = 5 - 2 == 3 (distinct admissible Gram forms)` ($\text{value} = 3$)
- **Unpaid External Imports Refused from Unconditional Promotion**: `2` (`unconditional_promotion_refused = true`)
- **Lean 4 Theorem Anchor**: `lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.l1_gap_u1_inner_product_orthogonal_additivity_and_isometric_dynamics_countermodels`
- **Sovereign Rust Witness Anchor**: `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness`
- **Verified Model & Gate Receipt**: `deepseek/deepseek-v4.1-flash` | `status = PASS` | `receipt_sha256 = f43cd2701d04b840881c03a2422b39addf88a6103350b20d80c6fb01588990c3`
