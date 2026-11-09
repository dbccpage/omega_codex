---
id: "DER-76"
code: "WDP-COUNTING-COST-FORCED-DECLARED-WINDOW"
title: "wdp_counting_cost_forced_declared_window"
stage: "06_wdp"
status: "DERIVED"
uuid: "42589ea3-63f1-521a-a080-d2347ebf8a40"
parents:
  - "OWE-01"
  - "OWE-03"
  - "DER-14"
  - "DER-27"
children:
  - "DER-77"
  - "DER-78"
  - "DER-80"
  - "DER-81"
ledger_rows:
  - "N14"
  - "OQ-07"
  - "RT-11"
lean_module: "WitnessedDifference.CountingCost"
lean_theorems:
  - "iabs_nonneg"
  - "iabs_of_nonneg"
  - "iabs_neg"
  - "cost_nonneg"
  - "counting_cost_forced"
  - "counting_cost_forced_weighted"
python_oracle: "code/python/src/wdp/chapters/ch08_multiplicity_weight.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-76: Bare Counting with Disjoint Additivity Forces an l1 Cost on a Declared Window

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-76` (`WDP-COUNTING-COST-FORCED-DECLARED-WINDOW`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 formalization in WitnessedDifference.CountingCost (Slice S1, 6 theorems, zero placeholders, zero Classical.choice): bare counting with disjoint additivity forces an l1 cost on a declared window with declared weights (iabs_nonneg, iabs_of_nonneg, iabs_neg, cost_nonneg, counting_cost_forced, counting_cost_forced_weighted).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.CountingCost`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.CountingCost` (`lean4/WitnessedDifference/CountingCost.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch08_multiplicity_weight.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.CountingCost` (`6` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch08_multiplicity_weight.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.CountingCost`
- **Source File**: `lean4/WitnessedDifference/CountingCost.lean`
- **Verification Receipt**: `docs/wdp_counting_cost_verification.json`

### 2.2 Primary Declarations & Theorems
- `iabs_nonneg`
- `iabs_of_nonneg`
- `iabs_neg`
- `cost_nonneg`
- `counting_cost_forced`
- `counting_cost_forced_weighted`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.CountingCost` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/chapters/ch08_multiplicity_weight.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.CountingCost` for which the target invariant fails in `code/python/src/wdp/chapters/ch08_multiplicity_weight.py`, or by a receipt hash mismatch in `docs/wdp_counting_cost_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `DER-14`, `DER-27`
- **Downstream Children**: `DER-77`, `DER-78`, `DER-80`, `DER-81`
