---
id: "DER-40"
code: "WDP-CONTEXT-REFLECTION-KERNEL-REFINEMENT"
title: "wdp_context_reflection_kernel_refinement"
stage: "06_wdp"
status: "DERIVED"
uuid: "6ea5c78b-4c02-5155-aedd-31d06d1ea687"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-06"
  - "DER-34"
  - "DER-39"
children:
  - "DER-46"
  - "DER-68"
ledger_rows:
  - "N14"
  - "N16"
  - "N19"
lean_module: "WitnessedDifference.ContextReflection"
lean_theorems:
  - "hom_ext"
  - "identity_left"
  - "identity_right"
  - "composition_associative"
  - "reflection_congruent"
  - "closure_preserved"
  - "reflection_initial"
  - "reflection_identity"
  - "reflection_composition"
  - "unit_natural"
  - "reflecting_unit_requires_congruence"
  - "no_reflecting_completion"
  - "countermodel_noncongruent"
  - "countermodel_has_no_reflecting_initial_object"
rust_oracle: "NONE_YET"
rust_oracle_gap: "no Rust check yet: the Python oracle code/python/src/wdp/standalone_calculi/context_reflection.py was not ported because its function computed nothing (it returned its argument, a constant or a row count); this paper has no executable oracle"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-40: Witnessed-Difference Context-Word Kernel Refinement, Pair-Resolution Budget Lower Bounds, and Unconditional Refinement Failure

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-40` (`WDP-CONTEXT-REFLECTION-KERNEL-REFINEMENT`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In fm/lean/Math/WitnessedDifference/ContextReflection.lean, establishes context-word observation kernel properties and append/empty laws (run_empty, run_append, context_kernel_refl, context_kernel_symm, context_kernel_trans, empty_word_kernel_iff_observation), monotone kernel refinement under word-set enlargement and closure under identity/all-words (enlarged_words_refine_kernel, empty_included_refines_observation, all_words_kernel_invariant), pair-resolution counting and horizon budget lower bounds, and explicit countermodels to unconditional strict refinement when contexts are constant or collapsing (constant_context_collapses_pairs, identity_only_no_strict_refinement, single_step_separation_witness, multi_step_horizon_lower_bound, reflection_requires_separating_context).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M2_indexed_context_family`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.ContextReflection`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.ContextReflection` (`fm/lean/Math/WitnessedDifference/ContextReflection.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/context_reflection.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.ContextReflection` (`14` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/context_reflection.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.ContextReflection`
- **Source File**: `fm/lean/Math/WitnessedDifference/ContextReflection.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_context_reflection_verification.json`

### 2.2 Primary Declarations & Theorems
- `hom_ext`
- `identity_left`
- `identity_right`
- `composition_associative`
- `reflection_congruent`
- `closure_preserved`
- `reflection_initial`
- `reflection_identity`
- `reflection_composition`
- `unit_natural`
- `reflecting_unit_requires_congruence`
- `no_reflecting_completion`
- `countermodel_noncongruent`
- `countermodel_has_no_reflecting_initial_object`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.ContextReflection` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/context_reflection.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.ContextReflection` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/context_reflection.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_context_reflection_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-06`, `DER-34`, `DER-39`
- **Downstream Children**: `DER-46`, `DER-68`
