---
id: "TFQ-0600"
code: "PGW-PO-000-MASTER-ANCHOR"
title: "po000-projection-obstruction-for-factorized-states"
stage: "03_finite_obstruction"
status: "PROVED_LEAN"
uuid: "fe3dd9fd-544b-50d3-9ce9-1bb8703fc783"
parents:
  - "TFQ-0003"
  - "TFQ-0326"
children:
  - "TFQ-0606"
  - "TFQ-0607"
  - "TFQ-0609"
  - "TFQ-0610"
  - "TFQ-0611"
  - "TFQ-0612"
  - "TFQ-0613"
ledger_rows:
  - "PO000-A1"
  - "PO000-A2"
lean_module: "ProjectionObstruction.Factorization.ProjectionFactor"
lean_theorems:
  - "ProjectionObstruction.Factorization.retract_idempotent"
  - "ProjectionObstruction.Factorization.leftover_with_still_picture"
rust_oracle: "code/rust/po/core_types.rs"
test_tiers:
  unit: "code/rust/tests/port/po/unit.rs"
  integration: "code/rust/tests/port/po/integration.rs"
  e2e: "code/rust/tests/port/po/e2e.rs"
  mutation: "code/rust/tests/port/po/mutation.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0600] po000-projection-obstruction-for-factorized-states

This derivation checks the Boolean retraction model in the linked Lean source. The [archived projection-obstruction paper](../../../atlas/papers/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md) supplies the broader motivation involving product-state dynamics. Its analytic claims about density operators, derivatives, normal velocity, and Hamiltonian flow are outside this model. The frontmatter's port oracle and test tiers identify the legacy port retained for the paper audit. The DAG links the direct Boolean check separately. [Action and projection research brief](evidence/action_projection_research/research_brief.md)

> **Stage**: `03_finite_obstruction` | **Status**: `PROVED_LEAN`  
> **UUID**: `fe3dd9fd-544b-50d3-9ce9-1bb8703fc783`  
> **Parent Derivation(s)**: TFQ-0003, TFQ-0326  
> **Lean 4 Correspondence**: `ProjectionObstruction.Factorization.ProjectionFactor` (`../../../fm/lean/Math/ProjectionObstruction/Factorization/ProjectionFactor.lean`)  
> **Direct Rust check**: [Boolean truth table](../../../code/rust/checks/checks_g09/tests/test_projection_factor_boolean.rs)

---

## §1. Mathematical Statement

### 1.1 Context & Scope
A state contains a Boolean chart value and a Boolean leftover value. The chart is the part retained by the retraction.

### 1.2 Formal Mathematical Statement
The retraction preserves the chart and sets the leftover to false. Applying it twice gives the same state as applying it once. The ambient step preserves the chart and sets the leftover to true. On an initial state without leftover, the ambient step leaves the slice while its retraction returns the initial state.

### 1.3 Admitted Structural Imports
- **Supplied**: The two Boolean fields and the specified retraction and ambient step.

### 1.4 Governing Obligation
Check idempotence and the possibility of an ambient change that the retraction does not distinguish.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Idempotence of the specified Boolean retraction and a hidden leftover after the specified ambient step.
2. **Scope boundary**: No analytic structure or physical dynamics enter the statement.
3. **The narrowest claim**: A fixed two-field state model exhibits projected stillness despite an ambient change.
4. **Open question**: A comparison to the archived product-state result requires a separate map and the analytic hypotheses of that result.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Factorization.ProjectionFactor`
- **Source File**: `../../../fm/lean/Math/ProjectionObstruction/Factorization/ProjectionFactor.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.Factorization.retract_idempotent`
- `ProjectionObstruction.Factorization.leftover_with_still_picture`

### 2.3 Axiom Audit & Proof Tactics
Both primary declarations are axiom-free. The [source-bound receipt](evidence/lean_receipts/po_factorization_projection_factor_verification.json) also records the remaining six declarations and their axiom dependencies.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
The [direct Rust check](../../../code/rust/checks/checks_g09/tests/test_projection_factor_boolean.rs) evaluates the retraction and ambient step on the same Boolean fields.

### 3.2 Algorithmic Complexity
The declared carrier has four states. The test visits all four and evaluates the finite maps directly.

### 3.3 Exact Arithmetic & Refusal Semantics
The check uses Boolean equality on the complete state and tests the two possible initial states on the slice.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
A counterexample to the specified Boolean retraction's idempotence or to the stated behavior on the slice would refute the corresponding statement.

### 4.2 Concrete Negative Controls & Countermodels
The check compares the full ambient state with its initial state and compares its retraction separately. For each initial state on the slice, the first comparison differs and the second agrees.

### 4.3 Test Suite Integration
The direct truth table and Lean receipt runners are listed in the DAG. The legacy port tiers in the frontmatter retain their source-audit role.

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0003, TFQ-0326
- **Outgoing Downstream Nodes**: TFQ-0606, TFQ-0607, TFQ-0609, TFQ-0610, TFQ-0611, TFQ-0612, TFQ-0613
