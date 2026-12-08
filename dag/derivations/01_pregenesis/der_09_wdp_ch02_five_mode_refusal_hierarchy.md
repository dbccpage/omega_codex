---
id: "DER-09"
code: "WDP-CH02-FIVE-MODE-REFUSAL-HIERARCHY"
title: "wdp_ch02_five_mode_refusal_hierarchy"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "048d5797-48ed-5d2e-89cb-f07ac5489745"
parents:
  - "OWE-01"
  - "OWE-03"
  - "DER-02"
  - "DER-05"
children:
  - "DER-10"
  - "DER-12"
  - "DER-17"
  - "DER-21"
  - "OWE-12"
  - "DER-28"
  - "DER-35"
  - "DER-36"
  - "DER-44"
  - "TFQ-0003"
  - "TFQ-0679"
ledger_rows:
  - "N12"
  - "N24"
lean_module: "RetentionAndRefusal"
lean_theorems:
  - "silent_eq_metaMarker"
  - "nonreify_data_preserved_on_dup"
  - "fact_state_changes_on_dup"
  - "reifyUntagged_grows_carrier_on_dup"
  - "tag_separates_reified_modes"
rust_oracle: "code/rust/src/wdp/sameness_and_refinement.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/cochains_obstruction.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-09: Five-Mode Refusal Hierarchy and Tagged vs Untagged Reification

- **Statement** Across the five refusal modes on duplicate events, silent suppression agrees with meta-marker logging on underlying data (`silent_eq_metaMarker`), non-reifying refusal preserves carrier state (`nonreify_data_preserved_on_dup`), while factual flagging alters fact state (`fact_state_changes_on_dup`) and untagged reification enlarges the carrier (`reifyUntagged_grows_carrier_on_dup`). Explicit tagging cleanly separates reified failure modes (`tag_separates_reified_modes`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host`, `S1_off_diagonal_pair_witness`, `S3_endomorphism_composition` (`OWE-01`, `OWE-03`), extending `DER-02` and `DER-05`. Holds on finite event histories equipped with explicit duplicate detection and a declared refusal-mode tag.

- **Discharges / Extends** Separates silent/non-reified error handling from fact-bearing and carrier-growing refusal reification (`RetentionAndRefusal`). Feeds `DER-10`, `DER-12`, `DER-17`, `DER-21`, `DER-28`, `TFQ-0003`, `TFQ-0679`.

- **Counterexamples / Excluded Scope** Without explicit refusal tags, `reifyUntagged` conflates genuine new carrier objects with duplicate-event refusals, and `silent` erasure removes trace evidence of repeated inputs (`silent_eq_metaMarker`).

- **Lean / Rust / Receipt Pointers** [RetentionAndRefusal Lean](../../../fm/lean/AnomalonCosmos/loose_files/RetentionAndRefusal.lean) · [Lean receipt](../integration/evidence/lean_receipts/retention_and_refusal_verification.json) · [Rust sameness module](../../../code/rust/wdp/sameness_and_refinement.rs) · [Rust cochains/obstruction tests](../../../code/rust/tests/port/wdp/cochains_obstruction.rs)

countermodel: Under `silent` mode or `reifyUntagged` without an explicit mode tag, duplicate presentation leaves either no carrier trace of the refusal or an untagged carrier element indistinguishable from a new object.

obstructs: Refusal accounting cannot distinguish silent no-ops from legitimate state invariants or untagged reifications without a typed refusal-mode tag.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-09` (`WDP-CH02-FIVE-MODE-REFUSAL-HIERARCHY`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
On duplicate inputs, silent refusal and external meta-markers leave data state unchanged; fact-bit recording mutates state without growing the item carrier; untagged and tagged reification grow the carrier by 1 while the tag bit separates their outputs.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `RetentionAndRefusal`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `RetentionAndRefusal` (`fm/lean/RetentionAndRefusal.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/sameness_and_refinement.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `RetentionAndRefusal` (`5` checked declaration(s)) and the executable checks in `code/python/src/wdp/sameness_and_refinement.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_boundary_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `RetentionAndRefusal`
- **Source File**: `fm/lean/RetentionAndRefusal.lean`
- **Verification Receipt**: `dag/derivations/integration/evidence/lean_receipts/retention_and_refusal_verification.json`

### 2.2 Primary Declarations & Theorems
- `silent_eq_metaMarker`
- `nonreify_data_preserved_on_dup`
- `fact_state_changes_on_dup`
- `reifyUntagged_grows_carrier_on_dup`
- `tag_separates_reified_modes`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `RetentionAndRefusal` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/sameness_and_refinement.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `RetentionAndRefusal` for which the target invariant fails in `code/python/src/wdp/sameness_and_refinement.py`, or by a receipt hash mismatch in `dag/derivations/integration/evidence/lean_receipts/retention_and_refusal_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_sameness_and_refinement_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `DER-02`, `DER-05`
- **Downstream Children**: `DER-10`, `DER-12`, `DER-17`, `DER-21`, `OWE-12`, `DER-28`, `DER-35`, `DER-36`, `DER-44`, `TFQ-0003`, `TFQ-0679`
