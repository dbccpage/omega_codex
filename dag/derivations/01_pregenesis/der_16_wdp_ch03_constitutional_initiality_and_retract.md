---
id: "DER-16"
code: "WDP-CH03-CONSTITUTIONAL-INITIALITY-AND-RETRACT"
title: "wdp_ch03_constitutional_initiality_and_retract"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "8ed7834a-99bf-5634-bdb2-0fa4be6e998a"
parents:
  - "OWE-01"
  - "OWE-02"
  - "DER-02"
children:
  - "DER-19"
  - "DER-68"
ledger_rows:
  - "N03"
  - "N04"
  - "N12"
lean_module: "InternalMetatheory"
lean_theorems:
  - "support_determines"
  - "support_determines_replay"
  - "interp_describe"
  - "allDescs_length"
  - "allDescs_complete"
  - "d20_unique_compliant"
  - "guard_independence_six_countermodels"
  - "extension_retract_to_U0"
rust_oracle: "code/rust/src/wdp/genesis_and_sn.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-16: Six-Guard Constitutional Self-Description, Behavioral Initiality, and Conservative Retract

- **Statement** Operational support determines single-step and multi-step replay (`support_determines`, `support_determines_replay`); the 6-Boolean descriptor `kernelDesc` executes under `interpStep` to the exact sealed step function (`interp_describe`). Across all 64 descriptors in `allDescs` (`allDescs_length = 64`), `kernelDesc` is the unique descriptor passing all six behavioral probes (`d20_unique_compliant`), each guard admits an independent failure countermodel (`guard_independence_six_countermodels`), and the panel-extended `CWorld` retracts conservatively onto `World` (`extension_retract_to_U0`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` and `S1_off_diagonal_pair_witness` (`OWE-01`, `OWE-02`), extending `DER-02`. Holds over the 6-guard descriptor space `allDescs` and `World`/`CWorld` step semantics.

- **Discharges / Extends** Isolates each of the six constitutional guards independently and ties `CWorld` back to `U0` conservatively. Feeds `DER-19` and `DER-68`.

- **Counterexamples / Excluded Scope** Six single-bit-flipped descriptors each pass five probes and fail exclusively on their omitted guard (`guard_independence_six_countermodels`). Conservativity holds on base `World` events and does not turn an available operation into a performed `Receipt` (`OccurrenceLadder`, `ContextProgram` vs `BypassContact`).

- **Lean / Rust / Receipt Pointers** [InternalMetatheory Lean](../../../fm/lean/Derivations/Studies/InternalMetatheory.lean) · [Lean receipt](evidence/lean_receipts/internal_metatheory_verification.json) · [Rust WDP module](../../../code/rust/wdp/genesis_and_sn.rs) · [Rust WDP tests](../../../code/rust/tests/port/wdp/modules.rs)

countermodel: Dropping any one of the six descriptor Booleans yields a candidate passing the remaining five probes while failing its isolated behavioral probe (`guard_independence_six_countermodels`).

obstructs: Any strict subset of the six constitutional guards cannot isolate `kernelDesc` behaviorally across the 64-descriptor space.

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation manuscript specifies the formal mathematical structure, constructive Lean 4.33.0 correspondence, executable Python/Rust verification mechanics, and falsification boundaries for node `DER-16` (`WDP-CH03-CONSTITUTIONAL-INITIALITY-AND-RETRACT`) within stage `01_pregenesis`.

### 1.2 Formal Mathematical Statement
Operational support supp determines single-step and multi-step replay; the 6-boolean descriptor kernelDesc executes under the family interpreter interpStep to the exact sealed step function (interp_describe); across all 64 descriptors in allDescs, kernelDesc is the unique descriptor passing all six behavioral probes (dedupAdmit, guardRequire, guardAccept, gateBudget, gateLicense, certRefusal), each guard has an independent countermodel failing only its dedicated probe, and the panel-extended kernel CWorld retracts conservatively to World on base events.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `S1_off_diagonal_pair_witness`
- **Carrier Domain**: Finite discrete types and exact integer or rational arithmetic over declared structures in `InternalMetatheory`.

### 1.4 Governing Obligation
Establish and check the invariant declarations in `InternalMetatheory` (`fm/lean/Studies/InternalMetatheory.lean`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `code/python/src/wdp/genesis_and_sn.py`.

### 1.5 Claim Hygiene Scope
- **What it supports**: The formal properties established by `InternalMetatheory` (`8` checked declaration(s)) and the executable checks in `code/python/src/wdp/genesis_and_sn.py` within the declared finite discrete model.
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
- `support_determines`
- `support_determines_replay`
- `interp_describe`
- `allDescs_length`
- `allDescs_complete`
- `d20_unique_compliant`
- `guard_independence_six_countermodels`
- `extension_retract_to_U0`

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
- **Upstream Parents**: `OWE-01`, `OWE-02`, `DER-02`
- **Downstream Children**: `DER-19`, `DER-68`
