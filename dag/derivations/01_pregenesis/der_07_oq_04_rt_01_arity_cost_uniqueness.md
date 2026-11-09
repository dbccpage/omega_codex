---
id: "DER-07"
code: "OQ-04-RT-01-ARITY-COST-UNIQUENESS"
title: "oq_04_rt_01_arity_cost_uniqueness"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "6cc718d4-6ab7-5147-acdd-80138488a061"
parents:
  - "OWE-01"
  - "OWE-03"
  - "DER-06"
children: []
ledger_rows:
  - "N29"
  - "OQ-04"
  - "RT-01"
lean_module: "MinimalSeparation"
lean_theorems:
  - "cost1_insufficient_general"
  - "genesis_mark_not_separable4"
  - "mu2_unique_general"
  - "mu2_unique_F_general"
  - "phiLinear4_strict"
  - "pow_pos_of_pos4"
  - "phiSingleHole4_strict"
  - "pow_succ_gap4"
  - "phiMultiHole4_strict"
  - "rt01_zero_unary_weight_three_item_countermodel"
python_oracle: "audit/2026-11-05_minimal_chain/9_oq01_to_oq04_checks.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-07: Unary Separator Uniqueness at Cost 2 and Zero-Unary-Weight Three-Item Countermodel (OQ-04 / RT-01)

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-07` (`OQ-04-RT-01-ARITY-COST-UNIQUENESS`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
For any arity weight phi : Nat -> Nat with phi(1) >= 1 and phi(1) < phi(k) for all k >= 2, no response list of total cost <= 1 separates (0, 1) from R2L4, and among 2-item responses [a, b] (mu1 = 2) with phiSum4 phi [a, b] <= phi(1), the unary separator U0_4 (and U0F_4) is unique up to regime isomorphism (OQ-04); if phi(1) = 0 is allowed without fixing response length to 2, the 3-item response [newForm 1, newForm 1, newInst 0 [0]] separates (0, 1) on R2L4 at phiSum4 = 0 with 2 forms instead of 1 (RT-01).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `MinimalSeparation`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `MinimalSeparation` (`lean4/MinimalSeparation.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `audit/2026-11-05_minimal_chain/9_oq01_to_oq04_checks.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `MinimalSeparation` (`10` checked declaration(s)) and the executable checks in `audit/2026-11-05_minimal_chain/9_oq01_to_oq04_checks.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `MinimalSeparation`
- **Source File**: `lean4/MinimalSeparation.lean`
- **Verification Receipt**: `docs/minimal_separation_verification.json`

### 2.2 Primary Declarations & Theorems
- `cost1_insufficient_general`
- `genesis_mark_not_separable4`
- `mu2_unique_general`
- `mu2_unique_F_general`
- `phiLinear4_strict`
- `pow_pos_of_pos4`
- `phiSingleHole4_strict`
- `pow_succ_gap4`
- `phiMultiHole4_strict`
- `rt01_zero_unary_weight_three_item_countermodel`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `MinimalSeparation` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `audit/2026-11-05_minimal_chain/9_oq01_to_oq04_checks.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i64`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `MinimalSeparation` for which the target invariant fails in `audit/2026-11-05_minimal_chain/9_oq01_to_oq04_checks.py`, or by a receipt hash mismatch in `docs/minimal_separation_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `DER-06`
- **Downstream Children**: Terminal / leaf verification node in stage.
