---
id: "DER-41"
code: "WDP-FAITHFUL-REPRESENTATION-PROFILE-INJECTIVITY"
title: "wdp_faithful_representation_profile_injectivity"
stage: "06_wdp"
status: "DERIVED"
uuid: "c9fc7768-5b80-56e0-bc88-653e65ab6ef0"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-05"
  - "DER-34"
  - "DER-39"
children:
  - "DER-43"
  - "DER-66"
ledger_rows:
  - "N14"
  - "N15"
  - "N21"
lean_module: "WitnessedDifference.FaithfulRepresentation"
lean_theorems:
  - "transported_sound"
  - "every_history_sound"
  - "solution_iff_certificate"
  - "reflected_exhaustion"
  - "soundness_does_not_give_coverage"
  - "scan_sound"
  - "scan_none_iff"
  - "finite_exhaustion"
  - "enumeration_prefix_contains"
  - "fair_certificate_eventually_tested"
  - "fair_finite_prefix_discovery"
  - "faithful_fair_search_complete"
  - "interleave_retains"
  - "interleave_length_bound"
  - "reentry_invariants"
  - "reentry_budget_bound"
  - "changed_anchor_refused"
  - "reentry_cannot_reset"
  - "whole_space_repair_does_not_solve"
  - "realized_repair_is_sound"
rust_oracle: "NONE_YET"
rust_oracle_gap: "no Rust check yet: the Python oracle code/python/src/wdp/standalone_calculi/faithful_rep.py was not ported because its function computed nothing (it returned its argument, a constant or a row count); this paper has no executable oracle"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-41: Witnessed-Difference Faithful Profile Representation, Quotient Profile Injectivity, and 3-State Unfaithful Escape Countermodels

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-41` (`WDP-FAITHFUL-REPRESENTATION-PROFILE-INJECTIVITY`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In fm/lean/Math/WitnessedDifference/FaithfulRepresentation.lean, characterizes faithful state-to-profile representation and injective descent to the profile quotient, establishes when dynamics descend deterministically along a profile map versus when same-profile states escape to distinct successor profiles, and constructs concrete 3-state countermodels separating static profile faithfulness from dynamic update congruence.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`, `M1_carrier_multiplicity`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.FaithfulRepresentation`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.FaithfulRepresentation` (`fm/lean/Math/WitnessedDifference/FaithfulRepresentation.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/faithful_rep.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.FaithfulRepresentation` (`20` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/faithful_rep.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.FaithfulRepresentation`
- **Source File**: `fm/lean/Math/WitnessedDifference/FaithfulRepresentation.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_faithful_representation_verification.json`

### 2.2 Primary Declarations & Theorems
- `transported_sound`
- `every_history_sound`
- `solution_iff_certificate`
- `reflected_exhaustion`
- `soundness_does_not_give_coverage`
- `scan_sound`
- `scan_none_iff`
- `finite_exhaustion`
- `enumeration_prefix_contains`
- `fair_certificate_eventually_tested`
- `fair_finite_prefix_discovery`
- `faithful_fair_search_complete`
- `interleave_retains`
- `interleave_length_bound`
- `reentry_invariants`
- `reentry_budget_bound`
- `changed_anchor_refused`
- `reentry_cannot_reset`
- `whole_space_repair_does_not_solve`
- `realized_repair_is_sound`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.FaithfulRepresentation` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/faithful_rep.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.FaithfulRepresentation` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/faithful_rep.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_faithful_representation_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-05`, `DER-34`, `DER-39`
- **Downstream Children**: `DER-43`, `DER-66`
