---
id: "DER-19"
code: "AUDIT-MINIMAL-CHAIN-CAMPAIGNS-1-TO-3"
title: "audit_minimal_chain_campaigns_1_to_3"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "0d737652-cfe7-5b3e-b306-e4e1ba8f1d2c"
parents:
  - "OWE-01"
  - "DER-16"
  - "DER-17"
  - "DER-18"
children:
  - "DER-28"
ledger_rows:
  - "OQ-01"
  - "OQ-02"
  - "OQ-03"
  - "OQ-04"
  - "OQ-05"
  - "OQ-06"
  - "OQ-07"
  - "OQ-08"
  - "RT-01"
  - "RT-02"
  - "RT-03"
  - "RT-04"
  - "RT-05"
  - "RT-06"
  - "RT-07"
  - "RT-08"
  - "RT-09"
  - "RT-10"
  - "RT-11"
  - "RT-12"
lean_module: "InternalMetatheory"
lean_theorems:
  - "oq08_singleton_discrepancy_regression"
  - "oq08_duplicate_view_regression"
  - "oq08_disabled_license_regression"
  - "oq08_no_new_separation_regression"
  - "oq08_full_guard_refinement_commutes_at_zero_adm_ret_cost"
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-19: Minimal Chain Audit, OQ-08 Guard Discrepancy Regressions, and Adapted 5-Gate Commutation (OQ-01 to OQ-08, RT-01 to RT-12)

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-19` (`AUDIT-MINIMAL-CHAIN-CAMPAIGNS-1-TO-3`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Exhibits 4 concrete regressions where legacy Represented.World refuses an addView event accepted by simplified HWorld (oq08_singleton_discrepancy_regression, oq08_duplicate_view_regression, oq08_disabled_license_regression, oq08_no_new_separation_regression) and shows that an adapted 5-gate FullWDPWorld commutes at c_adm = c_ret = 0 (oq08_full_guard_refinement_commutes_at_zero_adm_ret_cost; extended to multi-step traces and exact singleton-view guard equivalence in DER-28).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `InternalMetatheory`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `InternalMetatheory` (`fm/lean/Studies/InternalMetatheory.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `InternalMetatheory` (`5` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `InternalMetatheory`
- **Source File**: `fm/lean/Studies/InternalMetatheory.lean`
- **Verification Receipt**: `dag/derivations/01_pregenesis/evidence/lean_receipts/internal_metatheory_verification.json`

### 2.2 Primary Declarations & Theorems
- `oq08_singleton_discrepancy_regression`
- `oq08_duplicate_view_regression`
- `oq08_disabled_license_regression`
- `oq08_no_new_separation_regression`
- `oq08_full_guard_refinement_commutes_at_zero_adm_ret_cost`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `InternalMetatheory` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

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
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `InternalMetatheory` for which the target invariant fails in `code/python/src/wdp/genesis_and_sn.py`, or by a receipt hash mismatch in `dag/derivations/01_pregenesis/evidence/lean_receipts/internal_metatheory_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `DER-16`, `DER-17`, `DER-18`
- **Downstream Children**: `DER-28`

## Archived audit package

The [minimal-chain audit](der_19/evidence/minimal_chain/0_README.md) is preserved as one package. Its historical replay instructions refer to the checkout and revisions recorded in the audit.
