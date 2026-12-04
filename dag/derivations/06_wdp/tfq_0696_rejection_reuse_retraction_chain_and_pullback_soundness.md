---
id: "TFQ-0696"
code: "WDP-STANDALONE-REJECTION-REUSE"
title: "rejection-reuse-retraction-chain-and-pullback-soundness"
stage: "06_wdp"
status: "DERIVED"
uuid: "290e213b-7859-5a96-b45f-69602803838d"
parents:
  - "TFQ-0695"
children:
  - "TFQ-0697"
ledger_rows:
  - "WDP-EXT-11"
lean_module: "WitnessedDifference.RejectionReuse"
lean_theorems:
  - "g10_f01"
  - "g21_f12"
  - "f12_g21"
  - "decode_encode2"
  - "f01_g10_image"
  - "encode_decode_image"
  - "decoder_carrier1"
  - "decoder_carrier2"
  - "validity1"
  - "validity2"
  - "backward_forward"
  - "forward_backward"
  - "soundness_iff"
  - "coverage_iff"
  - "finite_soundness"
  - "finite_coverage"
  - "safe_union"
  - "guard_coverage_iff"
  - "rule_pullback0"
  - "rule_pullback2"
  - "bare_formula"
  - "guarded_formula"
  - "operating_threshold"
  - "setup_threshold"
  - "maximal_guard_formula"
  - "successful_trace_within_budget"
  - "nonreset_step"
  - "fuel_reset_excess"
  - "fixed_rule_blocks_task2"
  - "installation_unnecessary_witness"
rust_oracle: "code/rust/src/wdp_standalone_calculi/witnessed_reasoning.rs"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0696: Rejection Reuse Retraction Chain And Pullback Soundness

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `TFQ-0696` (`WDP-STANDALONE-REJECTION-REUSE`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
Sound pullback reuse of rejection rules across sectioned coarse-to-fine carrier towers and non-retraction counterexamples. Constructively formalized in Lean 4.33.0 module WitnessedDifference.RejectionReuse across 30 checked declaration(s): g10_f01, g21_f12, f12_g21, decode_encode2, f01_g10_image, encode_decode_image....

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.RejectionReuse`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.RejectionReuse` (`fm/lean/WitnessedDifference/RejectionReuse.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.RejectionReuse` (`30` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_tier5_adversarial_genesis_calculi_po.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.RejectionReuse`
- **Source File**: `fm/lean/WitnessedDifference/RejectionReuse.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_rejection_reuse_verification.json`

### 2.2 Primary Declarations & Theorems
- `g10_f01`
- `g21_f12`
- `f12_g21`
- `decode_encode2`
- `f01_g10_image`
- `encode_decode_image`
- `decoder_carrier1`
- `decoder_carrier2`
- `validity1`
- `validity2`
- `backward_forward`
- `forward_backward`
- `soundness_iff`
- `coverage_iff`
- `finite_soundness`
- `finite_coverage`
- `safe_union`
- `guard_coverage_iff`
- `rule_pullback0`
- `rule_pullback2`
- `bare_formula`
- `guarded_formula`
- `operating_threshold`
- `setup_threshold`
- `maximal_guard_formula`
- `successful_trace_within_budget`
- `nonreset_step`
- `fuel_reset_excess`
- `fixed_rule_blocks_task2`
- `installation_unnecessary_witness`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.RejectionReuse` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.RejectionReuse` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_rejection_reuse_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_tier5_adversarial_genesis_calculi_po.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `TFQ-0695`
- **Downstream Children**: `TFQ-0697`
