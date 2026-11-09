---
id: "DER-81"
code: "WDP-REDUCIBLE-BOOKKEEPING-AND-FINITE-SYMMETRY-OBSTRUCTION"
title: "wdp_reducible_bookkeeping_and_finite_symmetry_obstruction"
stage: "06_wdp"
status: "DERIVED"
uuid: "b6f5c73f-8b28-5a19-8011-3cab517cb181"
parents:
  - "OWE-01"
  - "OWE-03"
  - "DER-76"
  - "DER-55"
children:
  - "DER-82"
ledger_rows:
  - "N20"
  - "RT-11"
lean_module: "WitnessedDifference.BookkeepingObstruction"
lean_theorems:
  - "nonneg_pairs_self_dual"
  - "nonneg_splits_with_zero_pairing"
  - "cost_preserving_is_signed_permutation"
python_oracle: "code/python/src/wdp/chapters/ch08_multiplicity_weight.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-81: Self-Dual Nonnegative Cone Reducibility and Order-8 Counting Symmetry Obstruction

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-81` (`WDP-REDUCIBLE-BOOKKEEPING-AND-FINITE-SYMMETRY-OBSTRUCTION`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 formalization in WitnessedDifference.BookkeepingObstruction (Slice S6, 3 theorems, zero placeholders, zero Classical.choice): shows that the two-sector nonnegative cone is self-dual (nonneg_pairs_self_dual), decomposes into single-sector components with zero cross-pairing (nonneg_splits_with_zero_pairing), and admits only 8 cost-preserving integer linear automorphisms (cost_preserving_is_signed_permutation).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.BookkeepingObstruction`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.BookkeepingObstruction` (`lean4/WitnessedDifference/BookkeepingObstruction.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch08_multiplicity_weight.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.BookkeepingObstruction` (`3` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch08_multiplicity_weight.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.BookkeepingObstruction`
- **Source File**: `lean4/WitnessedDifference/BookkeepingObstruction.lean`
- **Verification Receipt**: `docs/wdp_bookkeeping_obstruction_verification.json`

### 2.2 Primary Declarations & Theorems
- `nonneg_pairs_self_dual`
- `nonneg_splits_with_zero_pairing`
- `cost_preserving_is_signed_permutation`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.BookkeepingObstruction` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.BookkeepingObstruction` for which the target invariant fails in `code/python/src/wdp/chapters/ch08_multiplicity_weight.py`, or by a receipt hash mismatch in `docs/wdp_bookkeeping_obstruction_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `DER-76`, `DER-55`
- **Downstream Children**: `DER-82`
