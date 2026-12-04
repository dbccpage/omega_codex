---
id: "DER-55"
code: "WDP-HIGHER-SIMPLICIAL-COHOMOLOGY-AND-PENTACHORON-EXACTNESS"
title: "wdp_higher_simplicial_cohomology_and_pentachoron_exactness"
stage: "06_wdp"
status: "DERIVED"
uuid: "d8d32eff-1cd8-5cec-b54f-d32230f9a9e8"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-13"
  - "DER-30"
  - "DER-51"
  - "DER-53"
children:
  - "OWE-10"
  - "IMG-01"
  - "DER-62"
  - "DER-74"
  - "DER-81"
ledger_rows:
  - "N27"
  - "N28"
  - "N29"
  - "N30"
  - "N31"
  - "OQ-02"
lean_module: "WitnessedDifference.HigherSimplicialCohomology"
lean_theorems:
  - "tetrahedron_euler_characteristic"
  - "tet_chain2_ext"
  - "tet_chain1_zero_ext"
  - "tet_d2_comp_d3_nilpotent"
  - "tet_d2_boundary_cancellation"
  - "hollow_tet_exact_2cochain_iff_bianchi_zero"
  - "hollow_tet_monopole_nonexact_witness"
  - "hollow_tet_l1_weak_duality"
  - "hollow_tet_l1_strong_duality"
  - "octahedron_euler_characteristic"
  - "oct_d2_boundary_cancellation"
  - "pentachoron_euler_characteristic"
  - "pent_cochain3_ext"
  - "pentachoron_d3_comp_d2_zero"
  - "pentachoron_3cocycle_exact_iff"
  - "cayley_isometry_w0"
  - "cayley_isometry_w1"
  - "cayley_isometry_w2"
  - "cayley_isometry_w_neg1"
  - "cayley_isometry_w_neg2"
  - "cayley_orthogonality_general"
rust_oracle: "code/rust/src/wdp/discrete_gauge_and_topology.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/cochains_obstruction.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-55: Hollow-Tetrahedron H^2(S^2; Z) Monopole Obstruction and Primal-Dual L1 Duality, 4-Simplex Pentachoron Exactness, and Discrete Cayley Orthogonality

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-55` (`WDP-HIGHER-SIMPLICIAL-COHOMOLOGY-AND-PENTACHORON-EXACTNESS`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In fm/lean/Math/WitnessedDifference/HigherSimplicialCohomology.lean, extends the constructive simplicial cochain calculus to degree-2 and degree-3 cochains on the hollow tetrahedron boundary dDelta^3 ~= S^2, octahedron, and 4-simplex pentachoron Delta^4: checks tetrahedron, octahedron, and pentachoron Euler characteristics and chain boundary nilpotence d2 o d3 = 0 (tetrahedron_euler_characteristic, tet_chain2_ext, tet_chain1_zero_ext, tet_d2_comp_d3_nilpotent, tet_d2_boundary_cancellation, octahedron_euler_characteristic, oct_d2_boundary_cancellation, pentachoron_euler_characteristic), establishes H^2(dDelta^3; Z) ~= Z exactness iff bianchiCharge F = 0 via rooted primitive primHollowTet2, non-exact unit monopole witness, and weak/strong primal-dual L1 minimum defect min_{omega in C^1} ||F - d1 omega||_1 = |bianchiCharge F| (hollow_tet_exact_2cochain_iff_bianchi_zero, hollow_tet_monopole_nonexact_witness, hollow_tet_l1_weak_duality, hollow_tet_l1_strong_duality), derives d3 o d2 = 0 and 3-cocycle exactness ker d3 = im d2 on the 4-simplex pentachoron Delta^4 via cone primitive primPentachoron3 (pent_cochain3_ext, pentachoron_d3_comp_d2_zero, pentachoron_3cocycle_exact_iff), and verifies discrete Cayley transform norm and column-orthogonality identities (cayley_isometry_w0, cayley_isometry_w1, cayley_isometry_w2, cayley_isometry_w_neg1, cayley_isometry_w_neg2, cayley_orthogonality_general).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.HigherSimplicialCohomology`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.HigherSimplicialCohomology` (`fm/lean/Math/WitnessedDifference/HigherSimplicialCohomology.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/discrete_gauge_and_topology.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.HigherSimplicialCohomology` (`21` checked declaration(s)) and the executable checks in `code/python/src/wdp/discrete_gauge_and_topology.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.HigherSimplicialCohomology`
- **Source File**: `fm/lean/Math/WitnessedDifference/HigherSimplicialCohomology.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_higher_simplicial_cohomology_verification.json`

### 2.2 Primary Declarations & Theorems
- `tetrahedron_euler_characteristic`
- `tet_chain2_ext`
- `tet_chain1_zero_ext`
- `tet_d2_comp_d3_nilpotent`
- `tet_d2_boundary_cancellation`
- `hollow_tet_exact_2cochain_iff_bianchi_zero`
- `hollow_tet_monopole_nonexact_witness`
- `hollow_tet_l1_weak_duality`
- `hollow_tet_l1_strong_duality`
- `octahedron_euler_characteristic`
- `oct_d2_boundary_cancellation`
- `pentachoron_euler_characteristic`
- `pent_cochain3_ext`
- `pentachoron_d3_comp_d2_zero`
- `pentachoron_3cocycle_exact_iff`
- `cayley_isometry_w0`
- `cayley_isometry_w1`
- `cayley_isometry_w2`
- `cayley_isometry_w_neg1`
- `cayley_isometry_w_neg2`
- `cayley_orthogonality_general`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.HigherSimplicialCohomology` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.HigherSimplicialCohomology` for which the target invariant fails in `code/python/src/wdp/discrete_gauge_and_topology.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_higher_simplicial_cohomology_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_discrete_gauge_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-13`, `DER-30`, `DER-51`, `DER-53`
- **Downstream Children**: `OWE-10`, `IMG-01`, `DER-62`, `DER-74`, `DER-81`
