---
id: "DER-10"
code: "OQ-03-RT-02-MEMORY-PACKET-16-OF-1024"
title: "oq_03_rt_02_memory_packet_16_of_1024"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "5b4dadba-dfa3-5c1e-a03f-9db97fdb240c"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-09"
children:
  - "IMG-09"
  - "DER-36"
ledger_rows:
  - "N07"
  - "N12"
  - "OQ-03"
  - "RT-02"
lean_module: "RetentionAndRefusal"
lean_theorems:
  - "oq03_retaining_count_eq_16"
  - "oq03_char_four_count_eq_16"
  - "oq03_retains_iff_four_conditions"
  - "oq03_drift_free_symmetric_count_eq_4"
  - "oq03_drift_free_implies_retains"
  - "oq03_factor_counts"
  - "oq03_condition_independence_witnesses"
  - "rt02_idle_drift_flips_on_two_steps"
  - "rt02_drift_free_all_idle_steps"
rust_oracle: "code/rust/src/wdp/sameness_and_refinement.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/cochains_obstruction.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-10: Exact 16/1024 Two-Step Retaining Laws, 4/1024 Drift-Free Law, and Multi-Step Idle Drift (OQ-03 / RT-02)

- **Statement** Over the finite enumeration of 1,024 bit-mask packets (`16 updates x 4 readouts x 16 comparison relations`), exactly 16 retain the binary distinction across two steps (`oq03_retaining_count_eq_16`), coinciding with the four-condition characterization (`oq03_char_four_count_eq_16`, `oq03_retains_iff_four_conditions`), and exactly 4 are idle drift-free and slot-symmetric (`oq03_drift_free_symmetric_count_eq_4`). Retaining packet `(9, 2, 9)` flips on two idle steps (`rt02_idle_drift_flips_on_two_steps`), whereas the 4 drift-free packets preserve `m` across arbitrary idle steps (`rt02_drift_free_all_idle_steps`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host`, `S1_off_diagonal_pair_witness`, `M2_indexed_context_family` (`OWE-01`, `OWE-03`, `OWE-04`), extending `DER-09`. Task: retain a 1-bit distinction over 2+ idle/update steps; comparison class: the 1,024 bit-mask memory packets `(update, readout, relation)` in `RetentionAndRefusal`; cost measure: surviving packet count (`16/1024` two-step retaining, `4/1024` drift-free).

- **Discharges / Extends** Resolves `OQ-03` within the 1,024 bit-mask packet class and isolates the `RT-02` two-step idle-drift countermodel showing why two-step retention fails to imply multi-step stability.

- **Counterexamples / Excluded Scope** Qualified per `GENESIS.md`: the 1,024 packets are bit-mask triples, NOT all `4^8 = 65,536` general Boolean maps `Bool^3 -> Bool^2`; no bijection or completeness claim over all 65,536 maps is made here. Also `packet (9, 2, 9)` satisfies two-step retention yet fails two consecutive idle steps (`rt02_idle_drift_flips_on_two_steps`).

- **Lean / Rust / Receipt Pointers** [RetentionAndRefusal Lean](../../../fm/lean/AnomalonCosmos/loose_files/RetentionAndRefusal.lean) · [Lean receipt](../integration/evidence/lean_receipts/retention_and_refusal_verification.json) · [Rust sameness module](../../../code/rust/wdp/sameness_and_refinement.rs) · [Rust cochains/obstruction tests](../../../code/rust/tests/port/wdp/cochains_obstruction.rs)

countermodel: Memory packet `(9, 2, 9)` retains distinction over a single transition yet reverses `m` after two idle steps (`rt02_idle_drift_flips_on_two_steps`), and general `Bool^3 -> Bool^2` maps (65,536 total) lie outside the enumerated 1,024-packet bit-mask class.

obstructs: Passing a two-step retention check does not yield multi-step idle invariance, and the `16/1024` count cannot be read as an exhaustive census of all arbitrary `Bool^3 -> Bool^2` transition maps.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-10` (`OQ-03-RT-02-MEMORY-PACKET-16-OF-1024`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Over the 1024 packets (16 updates x 4 readouts x 16 comparison relations, each a bit mask) enumerated in RetentionAndRefusal, exactly 16 retain the distinction over two steps (oq03_retaining_count_eq_16), the same 16 as the four-condition characterization (oq03_char_four_count_eq_16, oq03_retains_iff_four_conditions), and exactly 4 are idle drift-free and slot symmetric (oq03_drift_free_symmetric_count_eq_4), each of which retains (oq03_drift_free_implies_retains). The retaining packet (9, 2, 9) reads differently after one and after two idle steps (rt02_idle_drift_flips_on_two_steps), while an idle-identity update keeps m for any number of idle steps (rt02_drift_free_all_idle_steps). The packets are not all Boolean maps F : Bool^3 -> Bool^2 (there are 4^8 = 65536 of those); no encoding of such maps as packets is stated.

Correction, 2026-11-17 (external review): an earlier version called the 1024 packets truth tables for (x', m') = F(x, m, e).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `RetentionAndRefusal`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `RetentionAndRefusal` (`fm/lean/RetentionAndRefusal.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/sameness_and_refinement.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `RetentionAndRefusal` (`9` checked declaration(s)) and the executable checks in `code/python/src/wdp/sameness_and_refinement.py` within the declared finite discrete model.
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
- `oq03_retaining_count_eq_16`
- `oq03_char_four_count_eq_16`
- `oq03_retains_iff_four_conditions`
- `oq03_drift_free_symmetric_count_eq_4`
- `oq03_drift_free_implies_retains`
- `oq03_factor_counts`
- `oq03_condition_independence_witnesses`
- `rt02_idle_drift_flips_on_two_steps`
- `rt02_drift_free_all_idle_steps`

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
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-09`
- **Downstream Children**: `IMG-09`, `DER-36`
