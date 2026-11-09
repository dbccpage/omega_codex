---
id: "DER-52"
code: "WDP-LOCAL-COMPATIBILITY-AND-OVERLAP-FRUSTRATION"
title: "wdp_local_compatibility_and_overlap_frustration"
stage: "06_wdp"
status: "DERIVED"
uuid: "b9d91102-76c0-5183-b808-71a30bd01b9a"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-11"
  - "DER-15"
  - "DER-43"
  - "DER-51"
children:
  - "DER-73"
ledger_rows:
  - "N17"
  - "N18"
  - "N28"
  - "N30"
  - "OQ-06"
  - "RT-08"
  - "RT-10"
lean_module: "WitnessedDifference.LocalCompatibility"
lean_theorems:
  - "decoder_iff"
  - "quotient_decoder_iff"
  - "concrete_binary_decoder"
  - "blind_observer_collision"
  - "abs_le_iff"
  - "abs_triangle"
  - "local_readout_bound"
  - "conditioning_bound"
  - "common_report_error"
  - "triangle_circulation_invariant"
  - "corrected_triangle_gradient"
  - "actual_exchange_product"
  - "six_negative_hops_do_not_exchange"
  - "local_section_compatibility_necessary"
  - "three_window_frustrated_parity_obstruction"
python_oracle: "code/python/src/wdp/chapters/ch11_intersubjective_descent.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-52: Constructive Section-Backed and Quotient-Level Decoder Equivalence, Cleared-Denominator Readout Bounds, and 3-Window Overlap Frustration

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-52` (`WDP-LOCAL-COMPATIBILITY-AND-OVERLAP-FRUSTRATION`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean4/WitnessedDifference/LocalCompatibility.lean, constructs the Classical.choice-free Lean-core port of local observation completion and multi-window overlap compatibility: establishes constructive section-backed and quotient-level decoding criteria for observation maps obs : E -> R modulo a repair equivalence equiv (decoder_iff, quotient_decoder_iff), concrete 3-bit XOR repair-class recovery vs. blind-observer collision (concrete_binary_decoder, blind_observer_collision), cleared-denominator integer locality, conditioning, and two-state common-report separation bounds (abs_le_iff, abs_triangle, local_readout_bound, conditioning_bound, common_report_error), discrete triangle circulation and exchange-sign identities (triangle_circulation_invariant, corrected_triangle_gradient, actual_exchange_product, six_negative_hops_do_not_exchange), and pairwise overlap agreement for global sections paired with an explicit 3-window parity cycle that is locally satisfiable and pairwise compatible on every shared vertex yet admits no global section (local_section_compatibility_necessary, three_window_frustrated_parity_obstruction).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`, `S5_additive_cost_target`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.LocalCompatibility`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.LocalCompatibility` (`lean4/WitnessedDifference/LocalCompatibility.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/chapters/ch11_intersubjective_descent.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.LocalCompatibility` (`15` checked declaration(s)) and the executable checks in `code/python/src/wdp/chapters/ch11_intersubjective_descent.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.LocalCompatibility`
- **Source File**: `lean4/WitnessedDifference/LocalCompatibility.lean`
- **Verification Receipt**: `docs/wdp_local_compatibility_verification.json`

### 2.2 Primary Declarations & Theorems
- `decoder_iff`
- `quotient_decoder_iff`
- `concrete_binary_decoder`
- `blind_observer_collision`
- `abs_le_iff`
- `abs_triangle`
- `local_readout_bound`
- `conditioning_bound`
- `common_report_error`
- `triangle_circulation_invariant`
- `corrected_triangle_gradient`
- `actual_exchange_product`
- `six_negative_hops_do_not_exchange`
- `local_section_compatibility_necessary`
- `three_window_frustrated_parity_obstruction`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.LocalCompatibility` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/chapters/ch11_intersubjective_descent.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.LocalCompatibility` for which the target invariant fails in `code/python/src/wdp/chapters/ch11_intersubjective_descent.py`, or by a receipt hash mismatch in `docs/wdp_local_compatibility_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_canonical_chapters_06_to_11_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-11`, `DER-15`, `DER-43`, `DER-51`
- **Downstream Children**: `DER-73`
