---
id: "DER-71"
code: "WDP-BALANCE-PRESERVING-EDITS-AND-CYCLE-SPACE-INVARIANCE"
title: "wdp_balance_preserving_edits_and_cycle_space_invariance"
stage: "06_wdp"
status: "DERIVED"
uuid: "c9a9d2ef-1b86-57b2-892a-8042186c8b17"
parents:
  - "OWE-01"
  - "OWE-03"
  - "DER-38"
  - "DER-47"
children:
  - "IMG-06"
  - "IMG-07"
ledger_rows:
  - "OQ-02"
  - "RT-04"
  - "N26"
  - "N29"
lean_module: "WitnessedDifference.BalancePreservingEdits"
lean_theorems:
  - "gradient_balanced"
  - "cycle_add"
  - "update_outside_cycle"
  - "update_at_first_arc"
  - "zero_unit_update_nonzero"
  - "fill_balance_iff"
  - "preserved_cycle_when_entries_agree"
  - "directed_tetrahedron_identity"
  - "seven_faces_force_eighth"
  - "three_faces_do_not_force_fourth"
python_oracle: "code/python/src/wdp/standalone_calculi/balance_edits.py"
test_tiers:
  unit: "code/python/tests/unit/test_standalone_calculi_unit.py"
  integration: "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-71: Balance-Preserving Cochain Edits, Coboundary Perturbation Invariance, and Zero-Sum Cycle Conservation

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-71` (`WDP-BALANCE-PRESERVING-EDITS-AND-CYCLE-SPACE-INVARIANCE`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Constructive Lean 4.33.0 port of WitnessedDifference.BalancePreservingEdits (10 theorems, zero sorry, zero Classical.choice): shows that vertex-potential coboundary edits preserve closed-walk circulation sums and form an abelian group action on the space of edge cochains.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.BalancePreservingEdits`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.BalancePreservingEdits` (`lean4/WitnessedDifference/BalancePreservingEdits.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/balance_edits.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.BalancePreservingEdits` (`10` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/balance_edits.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.BalancePreservingEdits`
- **Source File**: `lean4/WitnessedDifference/BalancePreservingEdits.lean`
- **Verification Receipt**: `docs/wdp_balance_preserving_edits_verification.json`

### 2.2 Primary Declarations & Theorems
- `gradient_balanced`
- `cycle_add`
- `update_outside_cycle`
- `update_at_first_arc`
- `zero_unit_update_nonzero`
- `fill_balance_iff`
- `preserved_cycle_when_entries_agree`
- `directed_tetrahedron_identity`
- `seven_faces_force_eighth`
- `three_faces_do_not_force_fourth`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.BalancePreservingEdits` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/balance_edits.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.BalancePreservingEdits` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/balance_edits.py`, or by a receipt hash mismatch in `docs/wdp_balance_preserving_edits_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `DER-38`, `DER-47`
- **Downstream Children**: `IMG-06`, `IMG-07`
