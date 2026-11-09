---
id: "DER-47"
code: "WDP-ROOT-GAUGE-NORMALIZATION-SPANNING-TREE"
title: "wdp_root_gauge_normalization_spanning_tree"
stage: "06_wdp"
status: "DERIVED"
uuid: "32acbdb5-f990-5c9e-88cd-336a3a458160"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-13"
  - "DER-30"
  - "DER-38"
children:
  - "DER-50"
  - "DER-64"
  - "DER-71"
ledger_rows:
  - "N26"
  - "N27"
  - "N28"
  - "OQ-02"
lean_module: "WitnessedDifference.RootGaugeNormalization"
lean_theorems:
  - "potential_at_root"
  - "potential_after_shift"
  - "normal_after_shift"
  - "normal_column_at_nonroot"
  - "normal_preserves_loops"
  - "normal_preserves_two_way_sums"
  - "normal_preserves_round_sums"
  - "normal_is_idempotent"
  - "equal_normal_iff_gradient_difference"
  - "zero_normal_iff_exact_gradient"
  - "pullback_shift"
  - "renormalize_after_pullback"
  - "finite_obstruction_certificate_complete"
  - "finite_zero_normal_iff_exact_gradient"
  - "raising_changes_excess_by_gradient"
  - "raising_preserves_normal"
python_oracle: "code/python/src/wdp/genesis_bridges/root_gauge.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_bridges_unit.py"
  integration: "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-47: Witnessed-Difference Rooted Spanning-Tree Gauge Normalization, Fundamental Cycle Basis, and Unique Tree-Zero Gauge Representative

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-47` (`WDP-ROOT-GAUGE-NORMALIZATION-SPANNING-TREE`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean4/WitnessedDifference/RootGaugeNormalization.lean, establishes rooted spanning-tree gauge normalization for 1-cochains, shows that every 1-cochain is gauge-equivalent via a unique rooted 0-cochain potential to a normalized 1-cochain vanishing on all spanning-tree edges, and shows that fundamental chords capture the exact gauge-invariant cycle holonomy.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.RootGaugeNormalization`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.RootGaugeNormalization` (`lean4/WitnessedDifference/RootGaugeNormalization.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_bridges/root_gauge.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.RootGaugeNormalization` (`16` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_bridges/root_gauge.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.RootGaugeNormalization`
- **Source File**: `lean4/WitnessedDifference/RootGaugeNormalization.lean`
- **Verification Receipt**: `docs/wdp_root_gauge_normalization_verification.json`

### 2.2 Primary Declarations & Theorems
- `potential_at_root`
- `potential_after_shift`
- `normal_after_shift`
- `normal_column_at_nonroot`
- `normal_preserves_loops`
- `normal_preserves_two_way_sums`
- `normal_preserves_round_sums`
- `normal_is_idempotent`
- `equal_normal_iff_gradient_difference`
- `zero_normal_iff_exact_gradient`
- `pullback_shift`
- `renormalize_after_pullback`
- `finite_obstruction_certificate_complete`
- `finite_zero_normal_iff_exact_gradient`
- `raising_changes_excess_by_gradient`
- `raising_preserves_normal`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.RootGaugeNormalization` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_bridges/root_gauge.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.RootGaugeNormalization` for which the target invariant fails in `code/python/src/wdp/genesis_bridges/root_gauge.py`, or by a receipt hash mismatch in `docs/wdp_root_gauge_normalization_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_bridges_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_genesis_bridges_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-13`, `DER-30`, `DER-38`
- **Downstream Children**: `DER-50`, `DER-64`, `DER-71`
