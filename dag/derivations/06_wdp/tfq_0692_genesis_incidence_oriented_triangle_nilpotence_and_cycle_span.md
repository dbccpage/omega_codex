---
id: "TFQ-0692"
code: "WDP-STANDALONE-GENESIS-INCIDENCE"
title: "genesis-incidence-oriented-triangle-nilpotence-and-cycle-span"
stage: "06_wdp"
status: "DERIVED"
uuid: "8df27fb1-b6de-5d8e-b445-12fd61252632"
parents:
  - "TFQ-0691"
children:
  - "TFQ-0693"
ledger_rows:
  - "WDP-EXT-07"
lean_module: "WitnessedDifference.GenesisIncidence"
lean_theorems:
  - "combine_zero"
  - "d1_columns_independent"
  - "third_column_in_span"
  - "d1_as_combine"
  - "d1_image_is_plane"
  - "d1_kernel_is_cycle"
  - "boundary_boundary_filled"
  - "filled_kernel_equals_face_image"
  - "filled_face_is_injective"
  - "d1_columns_ok"
  - "d1_kernel_ok"
  - "d2_facts"
  - "d1_image_rank_eq"
  - "d1_kernel_dim_eq"
  - "d2_rank_eq"
  - "d1_rank_nullity"
  - "d2_rank_eq_kernel_dim"
  - "cycle_rational_betti"
  - "filled_rational_betti"
  - "cycle_incidence_eq"
  - "filled_incidence_eq"
  - "reversed_endpoint_refused"
  - "missing_face_refused"
  - "duplicate_cell_refused"
rust_oracle: "code/rust/src/wdp_standalone_calculi/witnessed_reasoning.rs"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0692: Genesis Incidence Oriented Triangle Nilpotence And Cycle Span

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0692` (`WDP-STANDALONE-GENESIS-INCIDENCE`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Oriented incidence boundary matrices on the elementary triangle, establishing d1 o d2 = 0 and rank-2 column span. Constructively formalized in Lean 4.33.0 module WitnessedDifference.GenesisIncidence across 24 checked declaration(s): combine_zero, d1_columns_independent, third_column_in_span, d1_as_combine, d1_image_is_plane, d1_kernel_is_cycle....

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.GenesisIncidence`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.GenesisIncidence` (`fm/lean/Math/WitnessedDifference/GenesisIncidence.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.GenesisIncidence` (`24` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_tier5_adversarial_genesis_calculi_po.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.GenesisIncidence`
- **Source File**: `fm/lean/Math/WitnessedDifference/GenesisIncidence.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_genesis_incidence_verification.json`

### 2.2 Primary Declarations & Theorems
- `combine_zero`
- `d1_columns_independent`
- `third_column_in_span`
- `d1_as_combine`
- `d1_image_is_plane`
- `d1_kernel_is_cycle`
- `boundary_boundary_filled`
- `filled_kernel_equals_face_image`
- `filled_face_is_injective`
- `d1_columns_ok`
- `d1_kernel_ok`
- `d2_facts`
- `d1_image_rank_eq`
- `d1_kernel_dim_eq`
- `d2_rank_eq`
- `d1_rank_nullity`
- `d2_rank_eq_kernel_dim`
- `cycle_rational_betti`
- `filled_rational_betti`
- `cycle_incidence_eq`
- `filled_incidence_eq`
- `reversed_endpoint_refused`
- `missing_face_refused`
- `duplicate_cell_refused`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.GenesisIncidence` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.GenesisIncidence` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_genesis_incidence_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_tier5_adversarial_genesis_calculi_po.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `TFQ-0691`
- **Downstream Children**: `TFQ-0693`
