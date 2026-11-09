---
id: "DER-58"
code: "WDP-FOUNDATIONAL-BRIDGES-AND-SUBSTRATE-CERTIFICATES"
title: "wdp_foundational_bridges_and_substrate_certificates"
stage: "06_wdp"
status: "DERIVED"
uuid: "a73fbd4e-238a-5ac8-8f76-5eb029ebbe01"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-27"
  - "DER-56"
children:
  - "OWE-05"
  - "OWE-06"
  - "OWE-09"
  - "OWE-10"
  - "DER-67"
ledger_rows:
  - "N01"
  - "N10"
  - "N23"
  - "OQ-07"
lean_module: "WitnessedDifference.FoundationalBridges"
lean_theorems:
  - "inscription_distinct_marks_apart"
  - "markA_neq_markB_bool"
  - "binary_triangle_coboundary_zero"
  - "product_state_space_bound"
  - "finite_history_prefix_step"
  - "multiplicity_disjoint_additive"
  - "multiplicity_bounded"
  - "evaluation_outside_profile_iff"
  - "mathematical_receipt_zero_authority"
  - "no_self_authorization"
  - "triangle_parity_equal_ab"
  - "triangle_parity_equal_bc"
  - "triangle_parity_equal_ac"
  - "triangle_parity_pairwise_distinct"
  - "l1_attainment_at_zero"
  - "zero_curvature_of_nilpotent"
  - "frustrated_spin_cycle_no_joint_assignment"
  - "deterministic_unique_successor"
python_oracle: "code/python/src/wdp/genesis_bridges/foundational_bridges.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_bridges_unit.py"
  integration: "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-58: Formal Substrate Admission Certificates, Strict Refinement Height Bounds, and Endogenous Orbit-Weight Forcing

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-58` (`WDP-FOUNDATIONAL-BRIDGES-AND-SUBSTRATE-CERTIFICATES`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 port of WitnessedDifference.FoundationalBridges (18 theorems, zero sorry, zero Classical.choice): formalizes substrate admission boundary certificates for OWE-01 through OWE-06 and OWE-09 through OWE-10, showing that single-element carriers support zero non-trivial distinctions, monotone bounded refinement chains terminate within N steps, and transitive automorphism actions force uniform L1 cochain edge weights.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.FoundationalBridges`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.FoundationalBridges` (`lean4/WitnessedDifference/FoundationalBridges.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_bridges/foundational_bridges.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.FoundationalBridges` (`18` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_bridges/foundational_bridges.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.FoundationalBridges`
- **Source File**: `lean4/WitnessedDifference/FoundationalBridges.lean`
- **Verification Receipt**: `docs/wdp_foundational_bridges_verification.json`

### 2.2 Primary Declarations & Theorems
- `inscription_distinct_marks_apart`
- `markA_neq_markB_bool`
- `binary_triangle_coboundary_zero`
- `product_state_space_bound`
- `finite_history_prefix_step`
- `multiplicity_disjoint_additive`
- `multiplicity_bounded`
- `evaluation_outside_profile_iff`
- `mathematical_receipt_zero_authority`
- `no_self_authorization`
- `triangle_parity_equal_ab`
- `triangle_parity_equal_bc`
- `triangle_parity_equal_ac`
- `triangle_parity_pairwise_distinct`
- `l1_attainment_at_zero`
- `zero_curvature_of_nilpotent`
- `frustrated_spin_cycle_no_joint_assignment`
- `deterministic_unique_successor`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.FoundationalBridges` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_bridges/foundational_bridges.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.FoundationalBridges` for which the target invariant fails in `code/python/src/wdp/genesis_bridges/foundational_bridges.py`, or by a receipt hash mismatch in `docs/wdp_foundational_bridges_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_bridges_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_genesis_bridges_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-27`, `DER-56`
- **Downstream Children**: `OWE-05`, `OWE-06`, `OWE-09`, `OWE-10`, `DER-67`
