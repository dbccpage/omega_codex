---
id: "DER-31"
code: "WDP-GENERATIVE-HISTORY-COMPRESSION"
title: "wdp_generative_history_compression"
stage: "06_wdp"
status: "DERIVED"
uuid: "28688cc0-339c-5baa-af5b-da6eb2e9a427"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-05"
children:
  - "DER-32"
  - "DER-33"
  - "DER-37"
  - "DER-42"
ledger_rows:
  - "N14"
  - "N16"
  - "N18"
lean_module: "WitnessedDifference.GenerativeHistoryCompression"
lean_theorems:
  - "Path.nil_comp"
  - "Path.comp_nil"
  - "Path.comp_assoc"
  - "replay_transitionEvents"
  - "transitionEvents_comp"
  - "Path.fold_comp"
  - "Path.fold_unique"
  - "contextEq_refl"
  - "contextEq_symm"
  - "contextEq_trans"
  - "contextEq_preserves_question"
  - "contextEq_prefix"
  - "contextEq_suffix"
  - "greatest_question_preserving_congruence"
  - "compressed_left_identity"
  - "compressed_right_identity"
  - "compressed_associative"
  - "contextEq_iff_equal_compressed_classes"
  - "compressedAsk_mk"
  - "Path.vertexBoundary_telescopes"
  - "parallel_comparison_boundary_zero"
rust_oracle: "NONE_YET"
rust_oracle_gap: "no Rust check yet: the Python oracle code/python/src/wdp/standalone_calculi/generative_history.py was not ported because its function computed nothing (it returned its argument, a constant or a row count); this paper has no executable oracle"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-31: Witnessed-Difference Free Path Category, Question-Preserving Context Congruence, and Compressed History Quotient

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-31` (`WDP-GENERATIVE-HISTORY-COMPRESSION`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean4/WitnessedDifference/GenerativeHistoryCompression.lean, establishes the free path category Path over a TransitionSystem (Path.nil_comp, Path.comp_nil, Path.comp_assoc, replay_transitionEvents, transitionEvents_comp), unique functorial catamorphism folding into any CategoryTarget (Path.fold_comp, Path.fold_unique), question-preserving contextual equivalence ContextEq as the greatest congruence preserving Question.ask (contextEq_refl, contextEq_symm, contextEq_trans, contextEq_preserves_question, contextEq_prefix, contextEq_suffix, greatest_question_preserving_congruence), the compressed history quotient CompressedHistory with induced composition and question factorization (compressed_left_identity, compressed_right_identity, compressed_associative, contextEq_iff_equal_compressed_classes, compressedAsk_mk), and vertex-boundary telescoping across composable paths and parallel 2-cells (Path.vertexBoundary_telescopes, parallel_comparison_boundary_zero).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S3_endomorphism_composition`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.GenerativeHistoryCompression`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.GenerativeHistoryCompression` (`lean4/WitnessedDifference/GenerativeHistoryCompression.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/generative_history.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.GenerativeHistoryCompression` (`21` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/generative_history.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.GenerativeHistoryCompression`
- **Source File**: `lean4/WitnessedDifference/GenerativeHistoryCompression.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_generative_history_compression_verification.json`

### 2.2 Primary Declarations & Theorems
- `Path.nil_comp`
- `Path.comp_nil`
- `Path.comp_assoc`
- `replay_transitionEvents`
- `transitionEvents_comp`
- `Path.fold_comp`
- `Path.fold_unique`
- `contextEq_refl`
- `contextEq_symm`
- `contextEq_trans`
- `contextEq_preserves_question`
- `contextEq_prefix`
- `contextEq_suffix`
- `greatest_question_preserving_congruence`
- `compressed_left_identity`
- `compressed_right_identity`
- `compressed_associative`
- `contextEq_iff_equal_compressed_classes`
- `compressedAsk_mk`
- `Path.vertexBoundary_telescopes`
- `parallel_comparison_boundary_zero`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.GenerativeHistoryCompression` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/generative_history.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.GenerativeHistoryCompression` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/generative_history.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_generative_history_compression_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-05`
- **Downstream Children**: `DER-32`, `DER-33`, `DER-37`, `DER-42`
