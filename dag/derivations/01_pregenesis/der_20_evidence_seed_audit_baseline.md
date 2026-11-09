---
id: "DER-20"
code: "EVIDENCE-SEED-AUDIT-BASELINE"
title: "evidence_seed_audit_baseline"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "31505795-047f-5884-a2db-0c54a94e3006"
parents:
  - "OWE-01"
children: []
ledger_rows:
  - "N00"
  - "N12"
  - "N24"
lean_module: "NONE"
lean_theorems: []
python_oracle: "scripts/verify_genesis_record.py"
test_tiers:
  unit: "code/python/tests/unit/test_genesis_and_sn_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py"
  mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-20: Anchored Historical Seed Audit Record and Hash Manifest

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-20` (`EVIDENCE-SEED-AUDIT-BASELINE`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
The historical Genesis seed audit record in evidence/seed_audit_2026-11-01/ is preserved with SHA-256 integrity checks, normalized claim-class counts, and separation between historical narrative and constructive Lean 4 verification.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `NONE`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `NONE` (`NONE (Python-verified historical seed hash-manifest baseline)`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `scripts/verify_genesis_record.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `NONE` (`0` checked declaration(s)) and the executable checks in `scripts/verify_genesis_record.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `NONE`
- **Source File**: `NONE (Python-verified historical seed hash-manifest baseline)`
- **Verification Receipt**: `migration_inventory.json`

### 2.2 Primary Declarations & Theorems
- None (`lean_module: null` in `dag/derivation_dag.json`; classified as `NON_PERFECTED` in `docs/tripartite_correspondence_audit.json`).

### 2.3 Axiom Audit & Proof Tactics
Node `DER-20` is a Python-verified historical archive hash-manifest baseline without a Lean 4 formalization (`lean_module: null` in `dag/derivation_dag.json`). Integrity is checked by `scripts/verify_genesis_record.py` against `migration_inventory.json` and `SHA256SUMS`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `scripts/verify_genesis_record.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `NONE` for which the target invariant fails in `scripts/verify_genesis_record.py`, or by a receipt hash mismatch in `migration_inventory.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_genesis_and_sn_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`
- **Downstream Children**: Terminal / leaf verification node in stage.
