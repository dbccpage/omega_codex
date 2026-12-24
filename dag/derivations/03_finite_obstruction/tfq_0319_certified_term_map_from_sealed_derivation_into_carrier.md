---
id: "TFQ-0319"
code: "PGW-FO-SEALED-TERM-MAP"
title: "certified-term-map-from-sealed-derivation-into-carrier"
stage: "03_finite_obstruction"
status: "SOURCE_RECORD"
uuid: "c34f2334-02b2-58fa-a470-5ff473e457ac"
parents:
  - "TFQ-0003"
children:
  - "TFQ-0320"
ledger_rows:
  - "FO-S000-02"
lean_module: "ProjectionObstruction.Factorization.AuthorizationBoundary"
lean_theorems:
  - "ProjectionObstruction.Factorization.no_report_decision"
  - "ProjectionObstruction.Factorization.negative_fiber"
rust_oracle: "code/rust/po/receipts.rs"
test_tiers:
  unit: "code/rust/tests/port/po/unit.rs"
  integration: "code/rust/tests/port/po/integration.rs"
  e2e: "code/rust/tests/port/po/e2e.rs"
  mutation: "code/rust/tests/port/po/mutation.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0319] certified-term-map-from-sealed-derivation-into-carrier

The [two-mark receipt crosswalk](../integration/tfqm/stage_03_finite_obstruction.md#tfq-0319-and-the-sealed-receipt) gives the source witness, the Omega factorization theorem instantiated on its four pairings, and the outstanding certified term-map obligation.

> **Stage**: `03_finite_obstruction` | **Status**: `SOURCE_RECORD`  
> **UUID**: `c34f2334-02b2-58fa-a470-5ff473e457ac`  
> **Parent Derivation(s)**: TFQ-0003  
> **Lean 4 Correspondence**: `ProjectionObstruction.Factorization.AuthorizationBoundary` (`../../../fm/lean/Math/ProjectionObstruction/Factorization/AuthorizationBoundary.lean`)  
> **Rust Mechanization**: [Two-mark receipt fixture](../../../code/rust/tests/port/po/two_mark_receipt.rs)

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Admitting term maps between mechanical sealed derivations and semantic discrete carriers.

### 1.2 Formal Mathematical Statement
If two states share a report projection but disagree on an independently declared validity bit, no report-level decider factors through the report projection alone.

### 1.3 Admitted Structural Imports
- **Admitted**: Typed state spaces, boolean validity functions, and projection maps.

### 1.4 Governing Obligation
Supply a certified term map into the carrier while isolating authorization from unaugmented reports.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Strict obstruction against factoring unaugmented decision procedures through non-injective report maps.
2. **What it does not support**: Unbounded operational deciders reading out-of-band side information.
3. **The narrowest defensible claim**: When fibers of a report projection contain differing validity evaluations, no report-only map reproduces validity.
4. **The next test needed**: Adversarially inject erased distinction bits and check fail-closed refusal.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Factorization.AuthorizationBoundary`
- **Source File**: `../../../fm/lean/Math/ProjectionObstruction/Factorization/AuthorizationBoundary.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.Factorization.no_report_decision`
- `ProjectionObstruction.Factorization.negative_fiber`

### 2.3 Two-mark instantiation

The [Lean adapter](../../../lean4/ProjectionObstruction/Factorization/AuthorizationBoundary/TwoMarkReport.lean) proves `receipt_does_not_determine_edge` and `index_determines_edge` for the same four pairings. The adapter uses the independently supplied map index. Its readout is the edge bit, and the certified term map from the sealed derivation remains an open obligation. The [Stage 03 crosswalk](../integration/tfqm/stage_03_finite_obstruction.md#tfq-0319-and-the-sealed-receipt) records the axiom census.

---

## §3. Computational checks

The [Rust fixture](../../../code/rust/tests/port/po/two_mark_receipt.rs) enumerates the four maps. It asserts the four conflicting unordered pairs for the receipt-only report and the absence of collisions after retaining the map index.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Constructing a factorized decider across a non-constant fiber refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
A two-point fiber with identical report projection but distinct authorization flags.

### 4.3 Test Suite Integration

Run `cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test port_po sealed_receipt_and_two_mark_coboundaries`.

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0003
- **Outgoing Downstream Nodes**: TFQ-0320
