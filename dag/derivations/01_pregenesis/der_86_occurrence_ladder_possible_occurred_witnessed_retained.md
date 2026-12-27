---
id: "DER-86"
code: "OCCURRENCE-LADDER-POSSIBLE-OCCURRED-WITNESSED-RETAINED"
title: "occurrence_ladder_possible_occurred_witnessed_retained"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "068db972-f469-5a20-8c3a-a2d66a4459ab"
parents:
  - "OWE-01"
  - "OWE-02"
  - "OWE-03"
  - "OWE-04"
  - "DER-01"
  - "DER-02"
  - "DER-05"
children: []
ledger_rows:
  - "N03"
  - "N04"
  - "N08"
  - "N09"
  - "N12"
  - "RT-09"
lean_module: "OccurrenceLadder"
lean_theorems:
  - "irrefl_iff_witnessed_by_id"
  - "witnessed_implies_irrefl"
  - "constant_readout_witnesses_nothing"
  - "irrefl_iff_possibly_witnessed"
  - "no_readout_uniform_criterion"
  - "registerable_iff_ne"
  - "pair_has_separating_boolean_coarsening"
  - "triangle_needs_three"
  - "bit_cuts_incomparable"
  - "bit_register_on_prop_gives_wem"
  - "apart_irrefl"
  - "apart_symm"
  - "oriented_not_a_readout"
  - "gap_not_a_readout"
  - "apart_isApart_of_ne_dec"
  - "apart_isApart_of_decEq"
  - "located_dec"
  - "apart_isApart_of_located"
  - "prop_ne_cotrans_iff_wem"
  - "id_readout_on_prop_isApart_iff_wem"
  - "bit_register_on_prop_gives_isApart"
  - "W_irrefl"
  - "W_witnessed_by_Q"
  - "W_is_truncation"
  - "ne_statable_without_events"
  - "possible_not_witnessed"
  - "occurred_not_witnessed"
  - "occurred_witnessed"
  - "self_event_not_a_difference"
  - "multiplicity_invisible_event"
  - "orientation_lost_in_readout"
  - "forgotten_not_decodable"
  - "occurrence_not_decodable_from_W_Q"
  - "occModel_W"
  - "second_occurrence_not_decodable_from_W_Q"
  - "invariant_run_of_allowed"
  - "invariant_run"
  - "proj_preserved_run"
  - "observableNow_iff_W"
  - "readout_only_run_records_nothing"
  - "record_accepted"
  - "reread_same_inert"
  - "log_mem_persists"
  - "repetition_new_record_same_observable"
  - "observable_retained_under_reread_iff"
  - "record_persists_observable_lost"
  - "guarded_run_retains_observable"
  - "absorbing_stable_retains_nothing"
  - "reread_makes_observable_retroactively"
  - "toLog_step"
  - "witnessedAt_persists"
  - "record_witnessedAt_iff"
  - "observableNow_ne_witnessedAt"
  - "witnessedAt_ne_observableNow"
rust_oracle: "code/rust/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-86: Occurrence Ladder: Asserted, Irreflexive, Readout-Separated, Occurred, and Retained Witnessing

- **Statement** Separates the five rungs of the occurrence ladder—asserted difference, irreflexive difference, readout separation, recorded occurrence (`ReceiptState`), and retained observable consequence (`LogState`)—showing that possible witnessing reduces to irreflexivity via identity readout (`irrefl_iff_possibly_witnessed`), occurrence is not decodable from `(W, Q)` (`occurrence_not_decodable_from_W_Q`), readout-only runs record nothing (`readout_only_run_records_nothing`), and event-time receipts (`witnessedAt`) separate in both directions from present-day observability (`observableNow_ne_witnessedAt`, `witnessedAt_ne_observableNow`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host`, `S1_off_diagonal_pair_witness`, `S4_retention_state_bit`, and `M3_step_history_dynamics` (`OWE-01`, `OWE-02`, `OWE-03`, `OWE-04`), extending `DER-01`, `DER-02`, and `DER-05`. Holds across `EvModel`, `LogState`, and `ReceiptState` together with `U1` program/contact separation (`ContextProgram.compiledView` vs `BypassContact.Answered`).

- **Discharges / Extends** Formalizes why an available `Unpointed`/`U1` readout or `compiledView`/`replayP` operation does not constitute a performed occurrence receipt (`Receipt` / `BypassContact.Answered`), and links present-day reread retention (`observable_retained_under_reread_iff`) to durable event-time receipts (`witnessedAt_persists`).

- **Counterexamples / Excluded Scope** Readout-only executions and constant readouts leave the occurrence log empty (`readout_only_run_records_nothing`, `constant_readout_witnesses_nothing`); conversely, a logged event can lose present-day observability (`record_persists_observable_lost`). Likewise an available `U1` program evaluation (`ContextProgram.compiledView`/`replayP`) without a performed `BypassContact.Answered` / `Receipt` does not establish occurrence.

- **Lean / Rust / Receipt Pointers** [OccurrenceLadder Lean](../../../fm/lean/Aleph/1.2.0.0.63.OccurrenceLadder.lean) · [U1 ContextProgram Lean](../../../fm/lean/AnomalonCosmos/U1/ContextProgram.lean) · [U1 BypassContact Lean](../../../fm/lean/AnomalonCosmos/U1/BypassContact.lean) · [Lean receipt](lean_receipts_occurrence_ladder_verification.json) · [Rust WDP module](../../../code/rust/wdp/genesis_and_sn.rs) · [Rust WDP tests](../../../code/rust/tests/port/wdp/modules.rs)

countermodel: A readout-only `LogState` run records zero occurrence receipts (`readout_only_run_records_nothing`); `occurrence_not_decodable_from_W_Q` exhibits matching `(W, Q)` profiles with and without an occurred witness; and `ContextProgram.compiledView`/`replayP` availability does not produce a `BypassContact.Answered` `Receipt`.

obstructs: Readout-separated states (`W`, `Q`), available `Unpointed` comparisons, or compiled `U1` programs cannot establish occurred or witnessed status without a performed occurrence receipt (`ReceiptState` / `OWE-05`).

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-86` (`OCCURRENCE-LADDER-POSSIBLE-OCCURRED-WITNESSED-RETAINED`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
In fm/lean/Aleph/1.2.0.0.63.OccurrenceLadder.lean: separates asserted difference, irreflexive difference, readout separation, recorded occurrence, and retained observable consequence across the EvModel witness schema, LogState reread dynamics, and ReceiptState event-time receipts. Establishes that possible witnessing reduces to irreflexivity via the identity readout (irrefl_iff_possibly_witnessed), per-pair weak decidability or locatedness suffices for constructive cotransitivity of readout apartness while cotransitivity of the identity readout on Prop is equivalent to weak excluded middle (apart_isApart_of_ne_dec, apart_isApart_of_located, id_readout_on_prop_isApart_iff_wem), occurrence is not decodable from (W, Q) and readout-only runs record nothing (occurrence_not_decodable_from_W_Q, second_occurrence_not_decodable_from_W_Q, readout_only_run_records_nothing), current separation under reread persists iff the new readout preserves separation on logged pairs (observable_retained_under_reread_iff, guarded_run_retains_observable), and event-time receipts persist across all subsequent runs while separating from present-day observability in both directions (witnessedAt_persists, observableNow_ne_witnessedAt, witnessedAt_ne_observableNow).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S1_off_diagonal_pair_witness`, `S4_retention_state_bit`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `OccurrenceLadder`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `OccurrenceLadder` (`fm/lean/Aleph/1.2.0.0.63.OccurrenceLadder.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `OccurrenceLadder` (`54` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `OccurrenceLadder`
- **Source File**: `fm/lean/Aleph/1.2.0.0.63.OccurrenceLadder.lean`
- **Verification Receipt**: `dag/derivations/01_pregenesis/lean_receipts_occurrence_ladder_verification.json`

### 2.2 Primary Declarations & Theorems
- `irrefl_iff_witnessed_by_id`
- `witnessed_implies_irrefl`
- `constant_readout_witnesses_nothing`
- `irrefl_iff_possibly_witnessed`
- `no_readout_uniform_criterion`
- `registerable_iff_ne`
- `pair_has_separating_boolean_coarsening`
- `triangle_needs_three`
- `bit_cuts_incomparable`
- `bit_register_on_prop_gives_wem`
- `apart_irrefl`
- `apart_symm`
- `oriented_not_a_readout`
- `gap_not_a_readout`
- `apart_isApart_of_ne_dec`
- `apart_isApart_of_decEq`
- `located_dec`
- `apart_isApart_of_located`
- `prop_ne_cotrans_iff_wem`
- `id_readout_on_prop_isApart_iff_wem`
- `bit_register_on_prop_gives_isApart`
- `W_irrefl`
- `W_witnessed_by_Q`
- `W_is_truncation`
- `ne_statable_without_events`
- `possible_not_witnessed`
- `occurred_not_witnessed`
- `occurred_witnessed`
- `self_event_not_a_difference`
- `multiplicity_invisible_event`
- `orientation_lost_in_readout`
- `forgotten_not_decodable`
- `occurrence_not_decodable_from_W_Q`
- `occModel_W`
- `second_occurrence_not_decodable_from_W_Q`
- `invariant_run_of_allowed`
- `invariant_run`
- `proj_preserved_run`
- `observableNow_iff_W`
- `readout_only_run_records_nothing`
- `record_accepted`
- `reread_same_inert`
- `log_mem_persists`
- `repetition_new_record_same_observable`
- `observable_retained_under_reread_iff`
- `record_persists_observable_lost`
- `guarded_run_retains_observable`
- `absorbing_stable_retains_nothing`
- `reread_makes_observable_retroactively`
- `toLog_step`
- `witnessedAt_persists`
- `record_witnessedAt_iff`
- `observableNow_ne_witnessedAt`
- `witnessedAt_ne_observableNow`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `OccurrenceLadder` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_and_sn.py`
- **Rust Kernel Workspace**: `code/rust/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `OccurrenceLadder` for which the target invariant fails in `code/python/src/wdp/genesis_and_sn.py`, or by a receipt hash mismatch in `dag/derivations/01_pregenesis/lean_receipts_occurrence_ladder_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-02`, `OWE-03`, `OWE-04`, `DER-01`, `DER-02`, `DER-05`
- **Downstream Children**: Terminal / leaf verification node in stage.
