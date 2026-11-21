---
id: "TFQ-0689"
code: "WDP-CORE-FINITE-CARRIER-PRIMITIVES"
title: "wdp-core-finite-carrier-swap-and-summation-primitives"
stage: "06_wdp"
status: "DERIVED"
uuid: "a987b9ee-64f9-557a-8ae9-7759f49d6991"
parents:
  - "TFQ-0688"
children:
  - "TFQ-0690"
ledger_rows:
  - "WDP-EXT-04"
lean_module: "WitnessedDifference.Core"
lean_theorems:
  - "swapCore_swapCore"
  - "exists_ne"
  - "sumUniv_div"
  - "count_div_nonneg"
  - "div_self"
  - "List.sum_append"
rust_oracle: "code/rust/src/wdp/core_types.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/chapters.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0689: Wdp Core Finite Carrier Swap And Summation Primitives

## §1. Mathematical Statement

The historical `Core.Fintype` class carries `sum_div` as a supplied field. `sumUniv_div` projects that field. With two unit counts and divisor two, the sum of the integer quotients is zero and the quotient of the sum is one. The field therefore cannot be instantiated on a carrier with two or more elements. The legacy declarations remain bound to their original Lean source. [Rational list normalization, DER-9142](../09_information/der_9142_rational_multiplicity_normalization.md).

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0689` (`WDP-CORE-FINITE-CARRIER-PRIMITIVES`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Core finite-carrier involutions, distinctness witnesses, and integer summation primitives for Witnessed Difference modules. Constructively formalized in Lean 4.33.0 module WitnessedDifference.Core across 6 checked declaration(s): swapCore_swapCore, exists_ne, sumUniv_div, count_div_nonneg, div_self, List.sum_append.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.Core`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.Core` (`lean4/WitnessedDifference/Core.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/core.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.Core` (`6` checked declaration(s)) and the executable checks in `code/python/src/wdp/core.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.Core`
- **Source File**: `lean4/WitnessedDifference/Core.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_core_verification.json`

### 2.2 Primary Declarations & Theorems
- `swapCore_swapCore`
- `exists_ne`
- `sumUniv_div`
- `count_div_nonneg`
- `div_self`
- `List.sum_append`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.Core` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/core.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.Core` for which the target invariant fails in `code/python/src/wdp/core.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_core_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_core_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `TFQ-0688`
- **Downstream Children**: `TFQ-0690`
