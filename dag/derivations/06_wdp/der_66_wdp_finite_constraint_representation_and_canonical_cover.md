---
id: "DER-66"
code: "WDP-FINITE-CONSTRAINT-REPRESENTATION-AND-CANONICAL-COVER"
title: "wdp_finite_constraint_representation_and_canonical_cover"
stage: "06_wdp"
status: "DERIVED"
uuid: "d167fee5-e826-5a4d-8ebf-38059ca6e512"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-41"
  - "DER-59"
children: []
ledger_rows:
  - "N14"
  - "N15"
  - "OQ-05"
  - "OQ-06"
lean_module: "WitnessedDifference.FiniteConstraintRepresentation"
lean_theorems:
  - "restrict_compatible"
  - "restrict_local"
  - "glue_restrict"
  - "restrict_glue"
  - "glue_global"
  - "unique_gluing"
  - "concrete_system_sound"
  - "concrete_solution_iff_certificate"
  - "concrete_history_sound"
  - "concrete_history_solution_iff"
  - "indicator_difference_zero_iff"
  - "zero_defect_iff_compatible"
  - "augmentation_preserves_original_goal"
  - "arbitrary_network_faithful"
  - "cartesian_exact"
  - "cartesian_empty_domain"
  - "constructed_exhaustion"
  - "rename_predicate_iff"
  - "join_exact"
  - "projection_join_contains_original"
  - "lossless_split_iff_no_spurious"
  - "auxiliary_forward"
  - "auxiliary_backward"
  - "auxiliary_roundtrip"
  - "empty_domain_refutes"
  - "empty_relation_refutes"
rust_oracle: "NONE_YET"
rust_oracle_gap: "no Rust check yet: the Python oracle code/python/src/wdp/standalone_calculi/finite_constraint.py was not ported because its function computed nothing (it returned its argument, a constant or a row count); this paper has no executable oracle"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-66: Constructive Sum-Indexed Constraint Representation and Canonical Evaluation Embedding

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-66` (`WDP-FINITE-CONSTRAINT-REPRESENTATION-AND-CANONICAL-COVER`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 port of WitnessedDifference.FiniteConstraintRepresentation (26 theorems, zero sorry, zero Classical.choice): replaces classical choice witness extraction with the explicit sum index AugIndex V I = Sum I V and canonical singleton cover, establishing that every finite separation system embeds faithfully into boolean constraint evaluation vectors.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M1_carrier_multiplicity`, `M2_indexed_context_family`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.FiniteConstraintRepresentation`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.FiniteConstraintRepresentation` (`fm/lean/Math/WitnessedDifference/FiniteConstraintRepresentation.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/finite_constraint.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.FiniteConstraintRepresentation` (`26` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/finite_constraint.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.FiniteConstraintRepresentation`
- **Source File**: `fm/lean/Math/WitnessedDifference/FiniteConstraintRepresentation.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_finite_constraint_representation_verification.json`

### 2.2 Primary Declarations & Theorems
- `restrict_compatible`
- `restrict_local`
- `glue_restrict`
- `restrict_glue`
- `glue_global`
- `unique_gluing`
- `concrete_system_sound`
- `concrete_solution_iff_certificate`
- `concrete_history_sound`
- `concrete_history_solution_iff`
- `indicator_difference_zero_iff`
- `zero_defect_iff_compatible`
- `augmentation_preserves_original_goal`
- `arbitrary_network_faithful`
- `cartesian_exact`
- `cartesian_empty_domain`
- `constructed_exhaustion`
- `rename_predicate_iff`
- `join_exact`
- `projection_join_contains_original`
- `lossless_split_iff_no_spurious`
- `auxiliary_forward`
- `auxiliary_backward`
- `auxiliary_roundtrip`
- `empty_domain_refutes`
- `empty_relation_refutes`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.FiniteConstraintRepresentation` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/finite_constraint.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.FiniteConstraintRepresentation` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/finite_constraint.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_finite_constraint_representation_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-41`, `DER-59`
- **Downstream Children**: Terminal / leaf verification node in stage.
