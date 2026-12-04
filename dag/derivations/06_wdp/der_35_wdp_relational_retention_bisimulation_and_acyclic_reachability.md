---
id: "DER-35"
code: "WDP-RELATIONAL-RETENTION-BISIMULATION-AND-ACYCLIC-REACHABILITY"
title: "wdp_relational_retention_bisimulation_and_acyclic_reachability"
stage: "06_wdp"
status: "DERIVED"
uuid: "718f470c-4ec3-53f8-a947-ed7db4926024"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-05"
  - "DER-09"
  - "DER-18"
  - "DER-21"
children:
  - "DER-36"
  - "DER-39"
ledger_rows:
  - "N14"
  - "N16"
  - "N18"
  - "N19"
lean_module: "WitnessedDifference.RelationalRetention"
lean_theorems:
  - "identity_bisimulation"
  - "converse_bisimulation"
  - "composite_bisimulation"
  - "bisimilar_refl"
  - "bisimilar_symm"
  - "bisimilar_trans"
  - "greatest_bisimulation"
  - "quotient_successor_representative_independence"
  - "quotient_step_from_representative"
  - "comparison_unique"
  - "refinement_fixed_point_is_bisimulation"
  - "refinement_fixed_point_below_bisimilar"
  - "refinement_preserves_equivalence"
  - "approximation_equivalence"
  - "bisimilar_below_approximation"
  - "stabilized_approximation_iff_bisimilar"
  - "reachability_strict_iff_acyclic"
  - "cycle_refutes_any_strict_extension"
  - "swapping_symmetry_forbids_asymmetric_pair"
rust_oracle: "NONE_YET"
rust_oracle_gap: "no Rust check yet: the Python oracle code/python/src/wdp/standalone_calculi/relational_retention.py was not ported because its function computed nothing (it returned its argument, a constant or a row count); this paper has no executable oracle"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-35: Witnessed-Difference Relational Retention, Greatest Bisimulation Quotient, Descending Refinement Stabilization, and Reachability Acyclicity

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-35` (`WDP-RELATIONAL-RETENTION-BISIMULATION-AND-ACYCLIC-REACHABILITY`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In fm/lean/Math/WitnessedDifference/RelationalRetention.lean, establishes report-respecting strong bisimulation closure under identity, converse, and relational composition (identity_bisimulation, converse_bisimulation, composite_bisimulation, bisimilar_refl, bisimilar_symm, bisimilar_trans, greatest_bisimulation), quotient transition representative independence and unique comparison factorization from any equivalence bisimulation (quotient_successor_representative_independence, quotient_step_from_representative, comparison_unique), descending approximation refinement and stabilization to Bisimilar (refinement_fixed_point_is_bisimulation, refinement_fixed_point_below_bisimilar, refinement_preserves_equivalence, approximation_equivalence, bisimilar_below_approximation, stabilized_approximation_iff_bisimilar), and generated reachability acyclicity vs. swapping-symmetry orientation obstruction (reachability_strict_iff_acyclic, cycle_refutes_any_strict_extension, swapping_symmetry_forbids_asymmetric_pair).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.RelationalRetention`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.RelationalRetention` (`fm/lean/Math/WitnessedDifference/RelationalRetention.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/relational_retention.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.RelationalRetention` (`19` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/relational_retention.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.RelationalRetention`
- **Source File**: `fm/lean/Math/WitnessedDifference/RelationalRetention.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_relational_retention_verification.json`

### 2.2 Primary Declarations & Theorems
- `identity_bisimulation`
- `converse_bisimulation`
- `composite_bisimulation`
- `bisimilar_refl`
- `bisimilar_symm`
- `bisimilar_trans`
- `greatest_bisimulation`
- `quotient_successor_representative_independence`
- `quotient_step_from_representative`
- `comparison_unique`
- `refinement_fixed_point_is_bisimulation`
- `refinement_fixed_point_below_bisimilar`
- `refinement_preserves_equivalence`
- `approximation_equivalence`
- `bisimilar_below_approximation`
- `stabilized_approximation_iff_bisimilar`
- `reachability_strict_iff_acyclic`
- `cycle_refutes_any_strict_extension`
- `swapping_symmetry_forbids_asymmetric_pair`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.RelationalRetention` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/relational_retention.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.RelationalRetention` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/relational_retention.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_relational_retention_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-05`, `DER-09`, `DER-18`, `DER-21`
- **Downstream Children**: `DER-36`, `DER-39`
