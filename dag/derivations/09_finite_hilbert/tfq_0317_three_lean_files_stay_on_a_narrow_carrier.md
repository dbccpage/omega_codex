# [TFQ-0317] Three Lean files stay on a narrow carrier

> **Stage**: `FINITE_HILBERT` | **Status**: `OPEN_OBLIGATION`  
> **UUID**: `00e5569d-d7d9-54f9-af6d-033630b0d8b3`  
> **Parent Derivation**: [TFQ-0316](tfq_0316_package_chapter_states_a_conditional_lift.md)

---

## 1. Abstract & Formal Statement

The finite obligation is to read the three Lean files as narrow. BornRedundancy.lean works with rational lists: normalization, ray comparison, a coordinate sign defect, and row sparsity. Its header stays inside propositional extensionality, classical choice, and quotient soundness, and it does not express a complex modulus. BornNormalization.lean is a two-level natural-number diagonal density and a binary POVM sum. FiniteQM.lean is a degree-4 polynomial identity on the rational unit sphere and five 2-by-2 import-independence countermodels. None of the three is a finite Hilbert carrier with complex structure.

### Governing Obligation
Cite BornRedundancy, BornNormalization, and FiniteQM only inside the narrow statements they contain.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `Born/quadratic readout (assumption)`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> The cited declarations live in lean4/original_lean_20260809/qm_l010_01_born_redundancy.lean (2,215 lines, Mathlib.Tactic import); repo-level lean4/quantum_mechanics copy is Mathlib-free but this extraction did not run a build. Zenodo 20683775 needs the narrowing erratum.

> [!WARNING]
> none for the finite rational statement. Ledger-cited names PaperQF002 / L010_01_BornRedundancy were not found as modules; BornRedundancy.lean (axioms include Classical.choice per its header) is the located home.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/quantum_mechanics/BornNormalization.lean`](../../../fm/lean/Math/QuantumInfo/BornNormalization.lean)
- [`lean4/quantum_mechanics/BornRedundancy.lean`](../../../fm/lean/Math/QuantumInfo/BornRedundancy.lean)
- [`lean4/quantum_mechanics/BornRedundancy.lean::listSum_normalize`](../../../fm/lean/Math/QuantumInfo/BornRedundancy.lean)
- [`lean4/quantum_mechanics/BornRedundancy.lean::normalize_idempotent`](../../../fm/lean/Math/QuantumInfo/BornRedundancy.lean)
- [`lean4/quantum_mechanics/BornRedundancy.lean::ray_quotient_classification`](../../../fm/lean/Math/QuantumInfo/BornRedundancy.lean)
- [`lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.fq_core_phase_sorkin_gleason_busch_tsirelson_dynamics_route_composition`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/DerivationDagQMClosure.lean)
- [`lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.l1_to_l2_and_cross_fragment_route_composition`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/DerivationDagQMClosure.lean)
- [`lean4/quantum_mechanics/FiniteQM.lean`](../../../lean4/FiniteQM.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `external:sha256:10accdc18b88414a6a931a9e7fc887c41090315925cc258605a210ae3a97c286::try_from_weights`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche14_cross_stage_route_composition_and_sorkin_hierarchy_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche5_full_dag_177_node_coverage_witness`

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0318](tfq_0318_float_lift_helper_is_not_the_exact_embedding.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Atlas Lineage**: `F001`, `F001.S000`, `F001.S000:001_from_primitive_difference_to_quantum_mechanics`, `F003`
- **Primary Source Paths**:
  - `external:sha256:ddbf8bad986fa5587b534c0f96f2c4ff370f95cb696c6245df0526d4bad32351`
  - `external:sha256:3429888abb5e68b4f86f2bd9efe085b8dcdc981179166df315b7b6acf23de0b6`
  - `external:sha256:aa96a8bb76ae8bc4e83571f57783f369b645332421db0e1fdd8a7d9cf333aac9`
  - `external:sha256:6d05310cee22614dcc62f1aa7f05a62186726cfb8fb84bbeae794d914805dc33`

---

## 6. Multi-Stage PFP & 4-Mission Operad Verification Receipt (`FQ-POWER-RULE-P2-SELECTION`)

- **AuthorityEffect**: `None` (`SPK-001`, `pfp-staged.0.3`, `COPP-v2-COMPACT`)
- **DAG Node & Stage**: `FQ-POWER-RULE-P2-SELECTION` (`FINITE_QM_CORE` / `PROVED_LEAN`)
- **Mined Operad Family (`M2`)**: `OP-FINITE_QM_CORE-FQ-POWER-RULE-P2-SELECTION`
- **`P*` Cochain Syndrome (`M1`, $C_4$ with $d_1 d_0 = 0$)**: `tree_potentials = [1040, -2080, 1560]`, `chord_potential = 1560`, `holonomy_gamma2 = 2080`
- **Finite Shadow Exact Witness (`M4`)**: `stage_route_shadow_invariant(FQ-POWER-RULE-P2-SELECTION): 4*idx(104) + 3*stage_rank(7) + route_degree(3) == 440` ($\text{value} = 440$)
- **Finite Countermodel / Obstruction Witness (`M3/M4`)**: `quotient_reduced_countermodel_defect(FQ-POWER-RULE-P2-SELECTION): R_raw(243) - G_cob(118) - S_decoy(7) == 118 (annihilating coboundary gauge shift G_cob and boundary sign double-count S_decoy under Congruence Ideal I)` ($\text{value} = 118$)
- **Unpaid External Imports Refused from Unconditional Promotion**: `2` (`unconditional_promotion_refused = true`)
- **Lean 4 Theorem Anchor**: `lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.fq_power_p2_cabello_146_and_weyl_commutant_irreducibility`
- **Sovereign Rust Witness Anchor**: `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness`
- **Verified Model & Gate Receipt**: `deepseek/deepseek-v4.1-flash` | `status = PASS` | `receipt_sha256 = b36e0d419a431191894e1a97ba700a6673edff00b31e359922c9699525df1673`
