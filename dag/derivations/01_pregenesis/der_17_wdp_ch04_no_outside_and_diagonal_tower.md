---
id: "DER-17"
code: "WDP-CH04-NO-OUTSIDE-AND-DIAGONAL-TOWER"
title: "wdp_ch04_no_outside_and_diagonal_tower"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "a707a01e-8513-5f8b-980c-ba5740192251"
parents:
  - "OWE-01"
  - "DER-06"
  - "DER-09"
children:
  - "DER-19"
  - "IMG-10"
ledger_rows:
  - "N11"
  - "N12"
  - "N24"
lean_module: "InternalMetatheory"
lean_theorems:
  - "effectual_outside_dichotomy"
  - "panel_equiv"
  - "unapplied_outside_leaves_separable_unchanged"
  - "panel_reentry_preserves_counts"
  - "diagNeg_differs_at_self"
  - "diagonal_non_exhaustion"
  - "tower_persists_at_every_stage"
  - "lt_maxNote_of_mem"
  - "tower_persists"
  - "evalOpt_typed_refusal_and_embedding"
python_oracle: "audit/2026-11-05_minimal_chain/10_post_seal_checks.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-17: Effectual-Outside Dichotomy, Panel Equivalence, and Interpreter Diagonal Non-Exhaustion

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-17` (`WDP-CH04-NO-OUTSIDE-AND-DIAGONAL-TOWER`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Worlds agreeing on operational support replay to identical support and identical violation/quiescence verdicts, whereas panel re-entry grows the represented view store by the re-entered panel size (effectual_outside_dichotomy); panel signature agreement is an equivalence relation; no internal evaluator eval : Code -> Code -> Bool represents its own diagonal negation diagNeg, and for any finite code list cs : List C and evaluator ev : C -> World -> Event -> World, diagEvent cs ev differs from every c in cs at (genesis, note 0), while Option ConstitutionDesc provides a typed refusal extension evalOpt.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `InternalMetatheory`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `InternalMetatheory` (`lean4/InternalMetatheory.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `audit/2026-11-05_minimal_chain/10_post_seal_checks.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `InternalMetatheory` (`10` checked declaration(s)) and the executable checks in `audit/2026-11-05_minimal_chain/10_post_seal_checks.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `InternalMetatheory`
- **Source File**: `lean4/InternalMetatheory.lean`
- **Verification Receipt**: `docs/internal_metatheory_verification.json`

### 2.2 Primary Declarations & Theorems
- `effectual_outside_dichotomy`
- `panel_equiv`
- `unapplied_outside_leaves_separable_unchanged`
- `panel_reentry_preserves_counts`
- `diagNeg_differs_at_self`
- `diagonal_non_exhaustion`
- `tower_persists_at_every_stage`
- `lt_maxNote_of_mem`
- `tower_persists`
- `evalOpt_typed_refusal_and_embedding`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `InternalMetatheory` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `audit/2026-11-05_minimal_chain/10_post_seal_checks.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i64`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `InternalMetatheory` for which the target invariant fails in `audit/2026-11-05_minimal_chain/10_post_seal_checks.py`, or by a receipt hash mismatch in `docs/internal_metatheory_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `DER-06`, `DER-09`
- **Downstream Children**: `DER-19`, `IMG-10`
