---
id: "DER-08"
code: "OQ-05-RT-09-MULTI-ROUND-CLOSURE"
title: "oq_05_rt_09_multi_round_closure"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "93391667-b0e0-5801-a3f5-8a4b1adda0de"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-06"
  - "DER-24"
children:
  - "DER-33"
ledger_rows:
  - "N12"
  - "OQ-05"
  - "RT-09"
lean_module: "MinimalSeparation"
lean_theorems:
  - "explicit_pair_round_bound"
  - "quotient_refinement_bound"
  - "quotient_refinement_from_one"
  - "strict_gap_for_n_ge_3"
  - "n3_unary_splits_two_pairs"
  - "rt09_unrequested_pair_recollapse_witness"
  - "rt09_fresh_form_strictly_refines_all_pairs"
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-08: Quotient-Refinement Round Bound and Explicit-vs-Derived Accounting Gap (OQ-05 / RT-09)

- **Statement** On a fixed finite carrier of size `n`, any `QuotRefRun` sequence whose transitions gain at least one equivalence class per round (`c + 1 <= c'`) satisfies `c0 + m <= n` and `m <= n - 1` when `1 <= c0` (`quotient_refinement_bound`, `quotient_refinement_from_one`), strictly below the explicit pair-demand bound `n * (n - 1) / 2` for `n >= 3` (`explicit_pair_round_bound`, `strict_gap_for_n_ge_3`). Introducing a fresh form on `n = 3` strictly refines all pairs (`rt09_fresh_form_strictly_refines_all_pairs`), whereas appending an instance of an existing form can re-collapse an unrequested pair (`rt09_unrequested_pair_recollapse_witness`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host`, `M2_indexed_context_family`, and `M3_step_history_dynamics` (`OWE-01`, `OWE-04`), extending `DER-06` and `DER-24`. Task: refine equivalence classes on a fixed `n`-element carrier; comparison class: `QuotRefRun` step sequences vs naive unordered-pair schedules; cost measure: round count `m` (`m <= n - 1` vs `n*(n-1)/2`).

- **Discharges / Extends** Bounds strict quotient-refinement horizon (`OQ-05`) and documents the `RT-09` re-collapse hazard when updates reuse existing forms rather than fresh forms. Connected to full `Regime4` transitions by `DER-24` and feeds `DER-33`.

- **Counterexamples / Excluded Scope** Reusing an existing form can cause an unrequested previously separated pair to re-collapse (`rt09_unrequested_pair_recollapse_witness`), violating monotone refinement unless steps introduce fresh forms or enforce global monotonicity.

- **Lean / Rust / Receipt Pointers** [MinimalSeparation Lean](../../../fm/lean/AnomalonCosmos/MinimalSeparation.lean) · [Lean receipt](evidence/lean_receipts/minimal_separation_verification.json) · [Rust WDP module](../../../code/rust/wdp/genesis_and_sn.rs) · [Rust WDP tests](../../../code/rust/tests/port/wdp/modules.rs)

countermodel: On `n = 3`, appending an instance referencing an existing form re-collapses an unrequested separated pair (`rt09_unrequested_pair_recollapse_witness`), failing per-step monotone refinement `c + 1 <= c'`.

obstructs: Unrestricted instance updates without fresh-form discipline cannot maintain the `m <= n - 1` quotient-refinement round bound.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-08` (`OQ-05-RT-09-MULTI-ROUND-CLOSURE`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
On a fixed finite carrier of size n (r.data = n fixed), any QuotRefRun sequence whose transitions satisfy per-step class-count growth c + 1 <= c' satisfies c0 + m <= n and m <= n - 1 when 1 <= c0 (quotient_refinement_bound, quotient_refinement_from_one), strictly below the explicit pair-demand bound n*(n - 1)/2 for n >= 3 (explicit_pair_round_bound, strict_gap_for_n_ge_3). Includes an n = 3 fresh-form existence witness (rt09_fresh_form_strictly_refines_all_pairs) and preserves the existing-form re-collapse counterexample (rt09_unrequested_pair_recollapse_witness) where appending an instance of an existing form can re-collapse an unrequested pair; connected to general Regime4 transitions by DER-24.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M2_indexed_context_family`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `MinimalSeparation`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `MinimalSeparation` (`fm/lean/Studies/MinimalSeparation.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `MinimalSeparation` (`7` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `MinimalSeparation`
- **Source File**: `fm/lean/Studies/MinimalSeparation.lean`
- **Verification Receipt**: `dag/derivations/01_pregenesis/evidence/lean_receipts/minimal_separation_verification.json`

### 2.2 Primary Declarations & Theorems
- `explicit_pair_round_bound`
- `quotient_refinement_bound`
- `quotient_refinement_from_one`
- `strict_gap_for_n_ge_3`
- `n3_unary_splits_two_pairs`
- `rt09_unrequested_pair_recollapse_witness`
- `rt09_fresh_form_strictly_refines_all_pairs`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `MinimalSeparation` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/genesis_and_sn.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `MinimalSeparation` for which the target invariant fails in `code/python/src/wdp/genesis_and_sn.py`, or by a receipt hash mismatch in `dag/derivations/01_pregenesis/evidence/lean_receipts/minimal_separation_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-06`, `DER-24`
- **Downstream Children**: `DER-33`
