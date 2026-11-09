---
id: "DER-65"
code: "WDP-MERON-THERMO-LIMIT-CONSTANTS-AND-WILSON-ACTION-BOUNDS"
title: "wdp_meron_thermo_limit_constants_and_wilson_action_bounds"
stage: "06_wdp"
status: "DERIVED"
uuid: "e238d4c6-627f-5d21-bc2c-bb7180d96a43"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-49"
  - "DER-53"
children:
  - "IMG-07"
  - "IMG-08"
ledger_rows:
  - "N26"
  - "N29"
  - "N30"
  - "OQ-07"
lean_module: "WitnessedDifference.MeronThermoLimitConstants"
lean_theorems:
  - "connected_series_converges"
  - "s1_denominator"
  - "s1_kotecky_preiss"
  - "m1_numerator"
  - "g_series_converges"
  - "sg_denominator"
  - "sg_kotecky_preiss"
  - "mg_numerator"
  - "mf_value"
  - "g_value"
  - "theta_star_window"
  - "theta_star_small"
  - "zero_mode_radius"
  - "lift_constant"
  - "lift_ratio"
  - "positivity_factor"
  - "positivity_window_double"
  - "positivity_window_in_disk"
python_oracle: "code/python/src/wdp/standalone_calculi/meron_thermo.py"
test_tiers:
  unit: "code/python/tests/unit/test_standalone_calculi_unit.py"
  integration: "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-65: Cleared-Denominator Meron Action Constants, Plaquette Frustration Thresholds, and Thermodynamic Scaling Bounds

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-65` (`WDP-MERON-THERMO-LIMIT-CONSTANTS-AND-WILSON-ACTION-BOUNDS`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 port of WitnessedDifference.MeronThermoLimitConstants (18 theorems, zero sorry, zero Classical.choice): formalizes exact cleared-denominator rational bounds for lattice plaquette frustration, meron half-flux action deficits, and extensive thermodynamic scaling constants.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.MeronThermoLimitConstants`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.MeronThermoLimitConstants` (`lean4/WitnessedDifference/MeronThermoLimitConstants.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/meron_thermo.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.MeronThermoLimitConstants` (`18` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/meron_thermo.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.MeronThermoLimitConstants`
- **Source File**: `lean4/WitnessedDifference/MeronThermoLimitConstants.lean`
- **Verification Receipt**: `docs/wdp_meron_thermo_limit_constants_verification.json`

### 2.2 Primary Declarations & Theorems
- `connected_series_converges`
- `s1_denominator`
- `s1_kotecky_preiss`
- `m1_numerator`
- `g_series_converges`
- `sg_denominator`
- `sg_kotecky_preiss`
- `mg_numerator`
- `mf_value`
- `g_value`
- `theta_star_window`
- `theta_star_small`
- `zero_mode_radius`
- `lift_constant`
- `lift_ratio`
- `positivity_factor`
- `positivity_window_double`
- `positivity_window_in_disk`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.MeronThermoLimitConstants` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/meron_thermo.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.MeronThermoLimitConstants` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/meron_thermo.py`, or by a receipt hash mismatch in `docs/wdp_meron_thermo_limit_constants_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-49`, `DER-53`
- **Downstream Children**: `IMG-07`, `IMG-08`
