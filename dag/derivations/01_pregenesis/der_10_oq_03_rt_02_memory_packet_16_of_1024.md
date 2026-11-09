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
python_oracle: "audit/2026-11-05_minimal_chain/9_oq01_to_oq04_checks.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-10: Exact 16/1024 Two-Step Retaining Laws, 4/1024 Drift-Free Law, and Multi-Step Idle Drift (OQ-03 / RT-02)

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-10` (`OQ-03-RT-02-MEMORY-PACKET-16-OF-1024`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Out of 2^10 = 1024 truth tables for (x', m') = F(x, m, e), 16 satisfy two-step retention (8 state updates x 2 output readouts), and 4 satisfy idle drift-freeness and slot symmetry; a law in the 16\4 slice that flips m on idle steps loses retention at 2 idle steps, whereas drift-free laws preserve memory across arbitrary idle horizons k >= 0.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S4_retention_state_bit`, `M3_step_history_dynamics`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `RetentionAndRefusal`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `RetentionAndRefusal` (`lean4/RetentionAndRefusal.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `audit/2026-11-05_minimal_chain/9_oq01_to_oq04_checks.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `RetentionAndRefusal` (`9` checked declaration(s)) and the executable checks in `audit/2026-11-05_minimal_chain/9_oq01_to_oq04_checks.py` within the declared finite discrete model.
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
- **Primary Python Oracle / Check Script**: `audit/2026-11-05_minimal_chain/9_oq01_to_oq04_checks.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i64`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `RetentionAndRefusal` for which the target invariant fails in `audit/2026-11-05_minimal_chain/9_oq01_to_oq04_checks.py`, or by a receipt hash mismatch in `docs/retention_and_refusal_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-09`
- **Downstream Children**: `IMG-09`, `DER-36`
