---
id: "TFQ-0688"
code: "WDP-CH04-COMPOSITION-LOCAL-RECOVERABILITY"
title: "composition-local-recoverability-and-witness-non-transitivity"
stage: "06_wdp"
status: "DERIVED"
uuid: "ea6c4c1d-44b7-5940-82b9-74b39529a563"
parents:
  - "TFQ-0687"
children:
  - "TFQ-0689"
ledger_rows:
  - "WDP-EXT-03"
lean_module: "WitnessedDifference.Composition"
lean_theorems:
  - "injective_of_locallyRecoverable"
  - "locallyRecoverable_of_injective"
  - "locallyRecoverable_iff_injective"
  - "dumpRight_not_recoverable"
  - "noSignalling_right"
  - "noSignalling_left"
  - "marginal_independent_of_choice"
  - "presentation_commutes_with_marginal"
  - "ofJoint_apply"
  - "jointOf_ofJoint"
  - "bil_eq_ofJoint"
  - "isEffect_single"
  - "composite_state_iff_joint_distribution"
  - "joint_unique"
  - "no_signalling_does_not_force_the_local_composite"
rust_oracle: "code/rust/src/wdp_standalone_calculi/witnessed_reasoning.rs"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0688: Composition Local Recoverability And Witness Non Transitivity

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0688` (`WDP-CH04-COMPOSITION-LOCAL-RECOVERABILITY`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Equivalence of local recoverability and injectivity on finite presentations, alongside explicit countermodels for composition preservation. Constructively formalized in Lean 4.33.0 module WitnessedDifference.Composition across 15 checked declaration(s): injective_of_locallyRecoverable, locallyRecoverable_of_injective, locallyRecoverable_iff_injective, dumpRight_not_recoverable, noSignalling_right, noSignalling_left....

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.Composition`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.Composition` (`fm/lean/Math/WitnessedDifference/Composition.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.Composition` (`15` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.Composition`
- **Source File**: `fm/lean/Math/WitnessedDifference/Composition.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_composition_verification.json`

### 2.2 Primary Declarations & Theorems
- `injective_of_locallyRecoverable`
- `locallyRecoverable_of_injective`
- `locallyRecoverable_iff_injective`
- `dumpRight_not_recoverable`
- `noSignalling_right`
- `noSignalling_left`
- `marginal_independent_of_choice`
- `presentation_commutes_with_marginal`
- `ofJoint_apply`
- `jointOf_ofJoint`
- `bil_eq_ofJoint`
- `isEffect_single`
- `composite_state_iff_joint_distribution`
- `joint_unique`
- `no_signalling_does_not_force_the_local_composite`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.Composition` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.Composition` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_composition_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `TFQ-0687`
- **Downstream Children**: `TFQ-0689`
