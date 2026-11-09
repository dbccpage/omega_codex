---
id: "DER-11"
code: "OQ-06-RT-05-RT-10-CHOICE-FREE-REPORT-FACTORIZATION"
title: "oq_06_rt_05_rt_10_choice_free_report_factorization"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "d8576d7c-5c6e-59b9-8449-63db85ce6dd7"
parents:
  - "OWE-01"
  - "DER-05"
children:
  - "DER-52"
ledger_rows:
  - "N18"
  - "N30"
  - "OQ-06"
  - "RT-05"
  - "RT-10"
lean_module: "RetentionAndRefusal"
lean_theorems:
  - "decode_implies_fiber_const"
  - "fiber_const_implies_decodeFin_exact"
  - "oq06_history_report_criterion_fin"
  - "rt10_decodeFin_order_and_default_invariant_on_image"
  - "rt10_decodeFin_off_image_eq_default"
  - "rt05_unaryCongruent_iff_fiberConstant_all"
  - "rt05_fiberConstant_fixed_D_not_unaryCongruent"
python_oracle: "audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-11: Choice-Free Finite Report Decoding, Image Invariance, and Global-vs-Finite Congruence (OQ-06 / RT-05 / RT-10)

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-11` (`OQ-06-RT-05-RT-10-CHOICE-FREE-REPORT-FACTORIZATION`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Over any finite history list H : List Hist with DecidableEq V, state factors through report on H iff state is constant on report-fibers, realized constructively by first-match lookup decodeFin without Classical.choice (OQ-06); on the report image of H, decodeFin is invariant under list reordering/duplication and fallback default changes, while off-image queries return defaultS (RT-10); global UnaryCongruent S phi is equivalent to fiber constancy across all finite lists D : List alpha, whereas fiber constancy on a single fixed list D = [false] is strictly weaker (RT-05).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `RetentionAndRefusal`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `RetentionAndRefusal` (`lean4/RetentionAndRefusal.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `RetentionAndRefusal` (`7` checked declaration(s)) and the executable checks in `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `RetentionAndRefusal`
- **Source File**: `lean4/RetentionAndRefusal.lean`
- **Verification Receipt**: `docs/retention_and_refusal_verification.json`

### 2.2 Primary Declarations & Theorems
- `decode_implies_fiber_const`
- `fiber_const_implies_decodeFin_exact`
- `oq06_history_report_criterion_fin`
- `rt10_decodeFin_order_and_default_invariant_on_image`
- `rt10_decodeFin_off_image_eq_default`
- `rt05_unaryCongruent_iff_fiberConstant_all`
- `rt05_fiberConstant_fixed_D_not_unaryCongruent`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `RetentionAndRefusal` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i64`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `RetentionAndRefusal` for which the target invariant fails in `audit/2026-11-05_minimal_chain/11_oq05_to_oq08_checks.py`, or by a receipt hash mismatch in `docs/retention_and_refusal_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `DER-05`
- **Downstream Children**: `DER-52`
