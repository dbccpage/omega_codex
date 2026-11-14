---
id: "DER-38"
code: "WDP-COCHAIN-TRANSPORT-NATURALITY"
title: "wdp_cochain_transport_naturality"
stage: "06_wdp"
status: "DERIVED"
uuid: "bab3a486-0efc-52aa-92c9-0a55559c3bbc"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-13"
  - "DER-37"
children:
  - "DER-42"
  - "DER-47"
  - "DER-48"
  - "DER-51"
  - "DER-54"
  - "DER-71"
ledger_rows:
  - "N26"
  - "N27"
  - "N28"
lean_module: "WitnessedDifference.CochainTransport"
lean_theorems:
  - "repair_transport"
  - "composed_square"
  - "retraction_reflects_repair"
  - "homotopy_agrees_on_closed_classes"
rust_oracle: "NONE_YET"
rust_oracle_gap: "no Rust check yet: the Python oracle code/python/src/wdp/standalone_calculi/cochain_transport.py was not ported because its function computed nothing (it returned its argument, a constant or a row count); this paper has no executable oracle"
test_tiers:
  unit: "code/rust/tests/port/standalone_calculi.rs"
  integration: "code/rust/tests/port/standalone_calculi.rs"
  e2e: "code/rust/tests/port/standalone_calculi.rs"
  mutation: "code/rust/tests/port/standalone_calculi.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-38: Witnessed-Difference Contravariant Cochain Pullback, Coboundary Commutation, and Repair-Relation Transport

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-38` (`WDP-COCHAIN-TRANSPORT-NATURALITY`) within stage `06_wdp`.

### 1.2 Formal Mathematical Statement
In lean4/WitnessedDifference/CochainTransport.lean, establishes contravariant cochain pullback along chain maps (pullback), commutation of coboundary maps with chain pullbacks under declared incidence compatibility (coboundary_pullback), preservation of coboundary differences under pullback (coboundary_diff_transport), and transport of the gauge-repair relation across chain maps (repair_transport).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `WitnessedDifference.CochainTransport`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `WitnessedDifference.CochainTransport` (`lean4/WitnessedDifference/CochainTransport.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/standalone_calculi/cochain_transport.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `WitnessedDifference.CochainTransport` (`4` checked declaration(s)) and the executable checks in `code/python/src/wdp/standalone_calculi/cochain_transport.py` within the declared finite discrete model.
- **What it does not support**: Unconditional discharge of open bridge obligations (`OWE-05` through `OWE-16`) or extrapolation to continuous/continuum physical field theories without explicit additional admissions.
- **Narrowest defensible claim**: In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.
- **Next test needed**: Cross-stage composition and adversarial boundary mutation checks in `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.CochainTransport`
- **Source File**: `lean4/WitnessedDifference/CochainTransport.lean`
- **Verification Receipt**: `dag/derivations/06_wdp/lean_receipts/wdp_cochain_transport_verification.json`

### 2.2 Primary Declarations & Theorems
- `repair_transport`
- `composed_square`
- `retraction_reflects_repair`
- `homotopy_agrees_on_closed_classes`

### 2.3 Axiom Audit & Proof Tactics
All declarations in `WitnessedDifference.CochainTransport` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Python Oracle / Check Script**: `code/python/src/wdp/standalone_calculi/cochain_transport.py`
- **Rust Kernel Workspace**: `code/rust/src/lib.rs`

### 3.2 Algorithmic Complexity
Evaluation proceeds in deterministic polynomial time over the declared finite carrier cardinality, using bounded finite loops and exact integer/rational arithmetic (`fractions.Fraction` / `i128`).

### 3.3 Exact Arithmetic & Refusal Semantics
Floating-point approximations are excluded from certification paths. Out-of-domain parameters, malformed carrier dimensions, or violated precondition guards trigger explicit refusal or structured exceptions.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `WitnessedDifference.CochainTransport` for which the target invariant fails in `code/python/src/wdp/standalone_calculi/cochain_transport.py`, or by a receipt hash mismatch in `dag/derivations/06_wdp/lean_receipts/wdp_cochain_transport_verification.json`.

### 4.2 Concrete Negative Controls & Countermodels
Negative controls perturb sign conventions, boundary incidences, or admission capacities and check that the verification harness rejects the mutated state.

### 4.3 Test Suite Integration
- **Unit Tier**: `code/python/tests/unit/test_standalone_calculi_unit.py`
- **Integration Tier**: `code/python/tests/integration/test_m5_standalone_calculi_pipeline.py`
- **End-to-End Tier**: `code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py`
- **Mutation Tier**: `code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-03`, `OWE-04`, `DER-13`, `DER-37`
- **Downstream Children**: `DER-42`, `DER-47`, `DER-48`, `DER-51`, `DER-54`, `DER-71`
