---
id: "TFQ-0555"
code: "PGW-WDP-BRIDGE-ONGOING-TO-WINDOW"
title: "wdp-bridge-ongoing-to-window"
stage: "06_wdp"
status: "OPEN_OBLIGATION"
uuid: "9bbf4493-1bac-5676-886a-9bd927e505f8"
parents:
  - "TFQ-0554"
children:
  - "TFQ-0558"
ledger_rows:
  - "WDP-CH05-B01"
lean_module: "WitnessedDifference.WdpBatch5"
lean_theorems:
  - "WitnessedDifference.WdpBatch5.antisym_excess_loop_zero"
  - "WitnessedDifference.WdpBatch5.antisym_excess_skew"
  - "WitnessedDifference.WdpBatch5.antisym_excess_raising_is_coboundary"
  - "WitnessedDifference.WdpBatch5.carrier_identification_breaks_same23_loop"
python_oracle: "code/python/src/wdp/sameness_and_refinement.py"
test_tiers:
  unit: "code/python/tests/unit/test_sameness_and_refinement_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0555] wdp-bridge-ongoing-to-window

> **Stage**: `06_wdp` | **Status**: `OPEN_OBLIGATION`  
> **UUID**: `9bbf4493-1bac-5676-886a-9bd927e505f8`  
> **Parent Derivation(s)**: TFQ-0554  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch5` (`lean4/WitnessedDifference/WdpBatch5.lean`)  
> **Python Mechanization**: `code/python/src/wdp/sameness_and_refinement.py` (`antisymmetrized_excess`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Bridging Genesis potential raising to WDP coboundaries is achieved through antisymmetrized cohomological excess.

### 1.2 Formal Mathematical Statement
The antisymmetrized excess $\delta_-(x, y) = e(x, y) - e(y, x)$ is skew-symmetric ($\delta_-(y, x) = -\delta_-(x, y)$) and vanishes on loops ($\delta_-(x, x) = 0$). Genesis potential raising $e'(x, y) = e(x, y) + g(x) - g(y)$ maps to an exact WDP coboundary shift $\delta'_-(x, y) = \delta_-(x, y) + 2(g(x) - g(y))$. Symmetric defects are invisible to $d_1 \delta_-$, and cross-carrier identification breaks $\mathrm{Same23}$ cycle consistency.

### 1.3 Admitted Structural Imports
- **Admitted**: Genesis excess valuations and WDP degree-1 cochain complexes.

### 1.4 Governing Obligation
Establish potential raising maps to exact coboundaries and demonstrate skew-symmetry of antisymmetrized excess.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact algebraic correspondence between Genesis potential shifts and WDP coboundaries.
2. **What it does not support**: Detection of symmetric defect terms through antisymmetrized cochains.
3. **The narrowest defensible claim**: Antisymmetrization maps potential raising to $2 d_0 g$ coboundary shifts while filtering symmetric defects.
4. **The next test needed**: Evaluate antisymmetrization on non-trivial directed graph excesses.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch5`
- **Source File**: `lean4/WitnessedDifference/WdpBatch5.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch5Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch5.antisym_excess_loop_zero`
- `WitnessedDifference.WdpBatch5.antisym_excess_skew`
- `WitnessedDifference.WdpBatch5.antisym_excess_raising_is_coboundary`
- `WitnessedDifference.WdpBatch5.carrier_identification_breaks_same23_loop`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch5` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/sameness_and_refinement.py`
- **Function**: `antisymmetrized_excess`

### 3.2 Algorithmic Complexity
Antisymmetrization in $O(1)$ subtractions per pair.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Exhibiting potential raising whose antisymmetrized shift is not an exact coboundary refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Checking that symmetric excess $e(x, y) = e(y, x)$ yields identically zero antisymmetrized cochain.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_sameness_and_refinement_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0554
- **Outgoing Downstream Nodes**: TFQ-0558
