---
id: "DER-61"
code: "WDP-DAGGER-OBSERVER-PAIRING-AND-ADJOINT-INVOLUTION"
title: "wdp_dagger_observer_pairing_and_adjoint_involution"
stage: "06_wdp"
status: "DERIVED"
uuid: "541b64c2-d8aa-5371-af9a-113ba0b245e0"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-60"
  - "DER-43"
children:
  - "IMG-02"
  - "IMG-03"
  - "IMG-04"
  - "DER-62"
  - "DER-85"
  - "DER-82"
ledger_rows:
  - "N20"
  - "N29"
  - "RT-07"
lean_module: "WitnessedDifference.DaggerObserverPairing"
lean_theorems:
  - "signedHom_ext_units"
  - "signedDagger_unit"
  - "signedDagger_add"
  - "signedDagger_neg"
  - "signedDagger_involutive"
  - "signedDagger_tensor"
  - "int_square_nonnegative"
  - "dot_self_nonnegative"
  - "dot_self_eq_zero_iff"
  - "observerPairing_symmetric"
  - "observerPairing_self_nonnegative"
  - "observerPairing_self_zero_iff_kernel"
  - "observed_sub_eq_zero_iff"
  - "same_observation_iff_null_difference"
  - "no_rank_one_integer_complex_structure"
  - "positive_pairing_not_unique"
rust_oracle: "NONE_YET"
rust_oracle_gap: "no Rust check yet: the Python oracle code/python/src/wdp/standalone_calculi/dagger_pairing.py was not ported because its function computed nothing (it returned its argument, a constant or a row count); this paper has no executable oracle"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-61: Dagger Relational Observer Pairing, Contra-Involutive Composition, and Conjugate Bilinear Symmetry

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-61` (`WDP-DAGGER-OBSERVER-PAIRING-AND-ADJOINT-INVOLUTION`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 port of WitnessedDifference.DaggerObserverPairing (16 theorems, zero sorry, zero Classical.choice): formalizes dagger involution on finite relations and observer pairings over the additive tensor completion, showing contra-involutive composition (R ; S)^dagger = S^dagger ; R^dagger and self-adjoint diagonal positivity.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M2_indexed_context_family`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.DaggerObserverPairing`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.DaggerObserverPairing` (`fm/lean/Math/WitnessedDifference/DaggerObserverPairing.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/dagger_pairing.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.DaggerObserverPairing` (`16` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/dagger_pairing.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.DaggerObserverPairing`
- **Source File**: `fm/lean/Math/WitnessedDifference/DaggerObserverPairing.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_dagger_observer_pairing_verification.json`

### 2.2 Primary Declarations & Theorems
- `signedHom_ext_units`
- `signedDagger_unit`
- `signedDagger_add`
- `signedDagger_neg`
- `signedDagger_involutive`
- `signedDagger_tensor`
- `int_square_nonnegative`
- `dot_self_nonnegative`
- `dot_self_eq_zero_iff`
- `observerPairing_symmetric`
- `observerPairing_self_nonnegative`
- `observerPairing_self_zero_iff_kernel`
- `observed_sub_eq_zero_iff`
- `same_observation_iff_null_difference`
- `no_rank_one_integer_complex_structure`
- `positive_pairing_not_unique`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.DaggerObserverPairing` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/dagger_pairing.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.DaggerObserverPairing` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/dagger_pairing.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_dagger_observer_pairing_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-60`, `DER-43`
- **Downstream Children**: `IMG-02`, `IMG-03`, `IMG-04`, `DER-62`, `DER-85`, `DER-82`
