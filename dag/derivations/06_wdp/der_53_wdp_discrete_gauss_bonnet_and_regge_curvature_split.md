---
id: "DER-53"
code: "WDP-DISCRETE-GAUSS-BONNET-AND-REGGE-CURVATURE-SPLIT"
title: "wdp_discrete_gauss_bonnet_and_regge_curvature_split"
stage: "06_wdp"
status: "DERIVED"
uuid: "e0848082-0f3e-5a99-906a-fef405bce83d"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-13"
  - "DER-30"
  - "DER-51"
children:
  - "IMG-08"
  - "DER-55"
  - "DER-62"
  - "DER-65"
  - "DER-74"
ledger_rows:
  - "N27"
  - "N28"
  - "N29"
  - "N30"
  - "OQ-02"
lean_module: "WitnessedDifference.DiscreteGaussBonnet"
lean_theorems:
  - "cochain2_ext"
  - "cochain_curvature_of_coboundary_zero"
  - "cochain_curvature_gauge_invariant"
  - "cochain_curvature_linear_scaling"
  - "tetrahedral_bianchi_identity"
  - "obl_r03_scaling_dichotomy_cochain_vs_regge"
  - "obl_r03_flat_hinge_with_arbitrary_cochain_curvature"
  - "obl_r03_zero_cochain_curvature_with_positive_regge_deficit"
  - "obl_r03_gauss_bonnet_vs_bianchi_sum_contrast"
  - "discrete_gauss_bonnet_triangulated_surface"
  - "platonic_triangulated_gauss_bonnet"
  - "obl_r01_any_light_cone_slope_by_spacing_calibration"
  - "obl_r01_spacing_calibration_injective"
  - "obl_r01_causal_character_depends_on_uncalibrated_spacing"
  - "obl_r01_manhattan_vs_euclidean_light_cone_anisotropy"
rust_oracle: "code/rust/src/wdp/discrete_gauge_and_topology.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/cochains_obstruction.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-53: Tetrahedral Bianchi Identity, Cochain Curvature vs. Regge Deficit Split, Combinatorial Discrete Gauss-Bonnet, and Lattice Light-Cone Calibration

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-53` (`WDP-DISCRETE-GAUSS-BONNET-AND-REGGE-CURVATURE-SPLIT`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In fm/lean/Math/WitnessedDifference/DiscreteGaussBonnet.lean, constructs the Classical.choice-free Lean-core port of CochainCurvatureReggeDeficit and discrete Gauss-Bonnet combinatorial identities: verifies tetrahedral cochain curvature d1(d0 phi) = 0, gauge invariance, linear scaling, and the oriented Bianchi identity bianchiCycleSum(d1 omega) = 0 (cochain2_ext, cochain_curvature_of_coboundary_zero, cochain_curvature_gauge_invariant, cochain_curvature_linear_scaling, tetrahedral_bianchi_identity), establishes the OBL-R03 split between scale-linear cochain curvature and scale-invariant Regge vertex deficit (obl_r03_scaling_dichotomy_cochain_vs_regge, obl_r03_flat_hinge_with_arbitrary_cochain_curvature, obl_r03_zero_cochain_curvature_with_positive_regge_deficit, obl_r03_gauss_bonnet_vs_bianchi_sum_contrast), derives the combinatorial discrete Gauss-Bonnet theorem 6*V - sumK = 6*(V - E + F) for closed triangulated surfaces and Platonic solids (discrete_gauss_bonnet_triangulated_surface, platonic_triangulated_gauss_bonnet), and formalizes OBL-R01 lattice light-cone spacing calibration and Manhattan vs. Euclidean anisotropy (obl_r01_any_light_cone_slope_by_spacing_calibration, obl_r01_spacing_calibration_injective, obl_r01_causal_character_depends_on_uncalibrated_spacing, obl_r01_manhattan_vs_euclidean_light_cone_anisotropy).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.DiscreteGaussBonnet`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.DiscreteGaussBonnet` (`fm/lean/Math/WitnessedDifference/DiscreteGaussBonnet.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/discrete_gauge_and_topology.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.DiscreteGaussBonnet` (`15` checked declaration(s)) and the executable checks in `code/python/src/wdp/discrete_gauge_and_topology.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.DiscreteGaussBonnet`
- **Source File**: `fm/lean/Math/WitnessedDifference/DiscreteGaussBonnet.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_discrete_gauss_bonnet_verification.json`

### 2.2 Primary Declarations & Theorems
- `cochain2_ext`
- `cochain_curvature_of_coboundary_zero`
- `cochain_curvature_gauge_invariant`
- `cochain_curvature_linear_scaling`
- `tetrahedral_bianchi_identity`
- `obl_r03_scaling_dichotomy_cochain_vs_regge`
- `obl_r03_flat_hinge_with_arbitrary_cochain_curvature`
- `obl_r03_zero_cochain_curvature_with_positive_regge_deficit`
- `obl_r03_gauss_bonnet_vs_bianchi_sum_contrast`
- `discrete_gauss_bonnet_triangulated_surface`
- `platonic_triangulated_gauss_bonnet`
- `obl_r01_any_light_cone_slope_by_spacing_calibration`
- `obl_r01_spacing_calibration_injective`
- `obl_r01_causal_character_depends_on_uncalibrated_spacing`
- `obl_r01_manhattan_vs_euclidean_light_cone_anisotropy`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.DiscreteGaussBonnet` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/discrete_gauge_and_topology.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.DiscreteGaussBonnet` for which the target invariant fails in `code/python/src/wdp/discrete_gauge_and_topology.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_discrete_gauss_bonnet_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_discrete_gauge_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-13`, `DER-30`, `DER-51`
- **Downstream Children**: `IMG-08`, `DER-55`, `DER-62`, `DER-65`, `DER-74`
