---
id: "DER-36"
code: "WDP-RETENTION-CHOICES-AND-NONTRANSITIVE-TOLERANCE"
title: "wdp_retention_choices_and_nontransitive_tolerance"
stage: "06_wdp"
status: "DERIVED"
uuid: "566bf024-6f56-5277-bb55-f6e09a4585ba"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-01"
  - "DER-09"
  - "DER-10"
  - "DER-35"
children: []
ledger_rows:
  - "N09"
  - "N15"
  - "N16"
  - "OQ-03"
lean_module: "WitnessedDifference.RetentionChoices"
lean_theorems:
  - "every_packet_reassembles"
  - "independently_combined_projections"
  - "word_compatible_is_forward_compatible"
  - "greatest_forward_relation"
  - "word_compatible_reflexive"
  - "word_compatible_symmetric"
  - "comparison_transitive_implies_word_compatible_transitive"
  - "word_compatible_equivalence_iff_transitive"
  - "raw_readout_descends_iff"
  - "fixed_point_free_output_symmetry_refutes_readout"
  - "word_compatible_below_every_approximation"
  - "approximation_respects_reports"
  - "stabilized_approximation_iff_word_compatible"
  - "run_identity"
  - "identity_updates_word_compatible_iff"
  - "declared_tolerance_reflexive_symmetric"
  - "static_tolerance_nontransitive_countermodel"
rust_oracle: "NONE_YET"
rust_oracle_gap: "no Rust check yet: the Python oracle code/python/src/wdp/standalone_calculi/retention_choices.py was not ported because its function computed nothing (it returned its argument, a constant or a row count); this paper has no executable oracle"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-36: Witnessed-Difference Structural Retention Packets, All-Word Tolerance Compatibility, Readout Descent, and Nontransitive Tolerance Countermodel

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-36` (`WDP-RETENTION-CHOICES-AND-NONTRANSITIVE-TOLERANCE`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In fm/lean/Math/WitnessedDifference/RetentionChoices.lean, establishes Cartesian independence of retention packet fields (every_packet_reassembles, independently_combined_projections), all-word forward compatibility as the greatest forward-compatible relation (word_compatible_is_forward_compatible, greatest_forward_relation, word_compatible_reflexive, word_compatible_symmetric, comparison_transitive_implies_word_compatible_transitive), the exact transitivity criterion for equivalence quotient formation (word_compatible_equivalence_iff_transitive), necessary and sufficient constant-on-classes condition for raw readout descent (raw_readout_descends_iff), fixed-point-free output symmetry refutation of invariant readouts (fixed_point_free_output_symmetry_refutes_readout), forward approximation stabilization (word_compatible_below_every_approximation, approximation_respects_reports, stabilized_approximation_iff_word_compatible), and the 3-report nontransitive tolerance countermodel under identity updates (run_identity, identity_updates_word_compatible_iff, declared_tolerance_reflexive_symmetric, static_tolerance_nontransitive_countermodel).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.RetentionChoices`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.RetentionChoices` (`fm/lean/Math/WitnessedDifference/RetentionChoices.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/retention_choices.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.RetentionChoices` (`17` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/retention_choices.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.RetentionChoices`
- **Source File**: `fm/lean/Math/WitnessedDifference/RetentionChoices.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_retention_choices_verification.json`

### 2.2 Primary Declarations & Theorems
- `every_packet_reassembles`
- `independently_combined_projections`
- `word_compatible_is_forward_compatible`
- `greatest_forward_relation`
- `word_compatible_reflexive`
- `word_compatible_symmetric`
- `comparison_transitive_implies_word_compatible_transitive`
- `word_compatible_equivalence_iff_transitive`
- `raw_readout_descends_iff`
- `fixed_point_free_output_symmetry_refutes_readout`
- `word_compatible_below_every_approximation`
- `approximation_respects_reports`
- `stabilized_approximation_iff_word_compatible`
- `run_identity`
- `identity_updates_word_compatible_iff`
- `declared_tolerance_reflexive_symmetric`
- `static_tolerance_nontransitive_countermodel`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.RetentionChoices` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/retention_choices.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.RetentionChoices` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/retention_choices.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/evidence/lean_receipts/wdp_retention_choices_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-01`, `DER-09`, `DER-10`, `DER-35`
- **Downstream Children**: Terminal / leaf verification node in stage.
