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
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-07: Unary Separator Uniqueness at Cost 2 and Zero-Unary-Weight Three-Item Countermodel (OQ-04 / RT-01)

- **Statement** For any arity weight `phi : Nat -> Nat` with `phi(1) >= 1` and `phi(1) < phi(k)` for all `k >= 2`, no response list of total cost `<= 1` separates `(0, 1)` on `R2L4` (`cost1_insufficient_general`), and among 2-item responses with `phiSum4 phi [a, b] <= 2 * phi(1)` (specifically bounded at minimal positive binary cost), the unary separator `U0_4` / `U0F_4` is unique up to regime isomorphism (`mu2_unique_general`, `mu2_unique_F_general`). When `phi(1) = 0` is permitted without fixing length 2 (`RT-01`), the 3-item response `[newForm 1, newForm 1, newInst 0 [0]]` separates `(0, 1)` at `phiSum4 = 0` using two forms instead of one (`rt01_zero_unary_weight_three_item_countermodel`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` and `S5_additive_cost_target` (`OWE-01`, `OWE-03`), extending `DER-06`. Task: separate pair `(0, 1)` on `R2L4`; comparison class: finite `Regime4` response lists under additive arity weights `phiSum4`; cost measure: summed arity weight (`phi(1) >= 1` strictness vs `phi(1) = 0`).

- **Discharges / Extends** Resolves `OQ-04` conditionally on positive strict arity weights (`phi(1) >= 1` and `phi(1) < phi(k)`) and isolates the `RT-01` countermodel demonstrating why positivity of unary weight is load-bearing.

- **Counterexamples / Excluded Scope** Under zero unary weight (`phi(1) = 0`), a 3-item response with two duplicate forms achieves cost 0, refuting uniqueness of the unary 2-item separator unless `phi(1) >= 1` or response length 2 is fixed as a term.

- **Lean / Rust / Receipt Pointers** [MinimalSeparation Lean](../../../fm/lean/AnomalonCosmos/MinimalSeparation.lean) · [Lean receipt](evidence/lean_receipts/minimal_separation_verification.json) · [Rust WDP module](../../../code/rust/wdp/genesis_and_sn.rs) · [Rust WDP tests](../../../code/rust/tests/port/wdp/modules.rs)

countermodel: With `phi(1) = 0`, the 3-item sequence `[newForm 1, newForm 1, newInst 0 [0]]` separates `(0, 1)` on `R2L4` at total weight `phiSum4 = 0` (`rt01_zero_unary_weight_three_item_countermodel`), introducing two forms instead of one.

obstructs: Arity-cost uniqueness (`OQ-04`) cannot be inferred from additive cost minimization unless strict positivity of unary weight (`phi(1) >= 1`) or fixed response length is imposed as an explicit term.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-07` (`OQ-04-RT-01-ARITY-COST-UNIQUENESS`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
For any arity weight phi : Nat -> Nat with phi(1) >= 1 and phi(1) < phi(k) for all k >= 2, no response list of total cost <= 1 separates (0, 1) from R2L4, and among 2-item responses [a, b] (mu1 = 2) with phiSum4 phi [a, b] <= phi(1), the unary separator U0_4 (and U0F_4) is unique up to regime isomorphism (OQ-04); if phi(1) = 0 is allowed without fixing response length to 2, the 3-item response [newForm 1, newForm 1, newInst 0 [0]] separates (0, 1) on R2L4 at phiSum4 = 0 with 2 forms instead of 1 (RT-01).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `MinimalSeparation`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `MinimalSeparation` (`fm/lean/Studies/MinimalSeparation.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `MinimalSeparation` (`10` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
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
- **Upstream Parents**: `OWE-01`, `OWE-03`, `DER-06`
- **Downstream Children**: Terminal / leaf verification node in stage.
