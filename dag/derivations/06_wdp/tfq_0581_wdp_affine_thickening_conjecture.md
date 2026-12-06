---
id: "TFQ-0581"
code: "PGW-WDP-AFFINE-THICKENING-CONJECTURE"
title: "wdp-affine-thickening-conjecture"
stage: "06_wdp"
status: "PROVED_LEAN"
uuid: "4d4a1f20-9065-524e-90f2-80958dd90878"
parents:
  - "TFQ-0558"
children:
  - "TFQ-0585"
ledger_rows:
  - "WDP-CH06-T01"
lean_module: "WitnessedDifference.WdpBatch6"
lean_theorems:
  - "WitnessedDifference.WdpBatch6.thickened_affine_cell_soundness"
  - "WitnessedDifference.WdpBatch6.thickened_affine_boundary_abstains"
  - "WitnessedDifference.WdpBatch6.thickened_affine_no_false_verdict"
  - "WitnessedDifference.WdpBatch6.thickened_affine_dyadic_covering_bound"
rust_oracle: "code/rust/src/wdp/discrete_gauge_and_topology.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/cochains_obstruction.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0581] wdp-affine-thickening-conjecture

> **Stage**: `06_wdp` | **Status**: `PROVED_LEAN`  
> **UUID**: `4d4a1f20-9065-524e-90f2-80958dd90878`  
> **Parent Derivation(s)**: TFQ-0558  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch6` (`fm/lean/WitnessedDifference/WdpBatch6.lean`)  
> **Python Mechanization**: `code/python/src/wdp/discrete_gauge_and_topology.py` (`classify_thickened_affine`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Physical observers with bounded measurement precision operate via thickened affine intervals that abstain near decision boundaries.

### 1.2 Formal Mathematical Statement
Let $c_0 < c_1$ be rational threshold centers and $\varepsilon \ge 0$ an error tolerance with $c_0 + \varepsilon < c_1 - \varepsilon$. The thickened affine classifier maps measurement $y$ to $\mathrm{DECIDE\_0}$ if $y \le c_0 + \varepsilon$, to $\mathrm{DECIDE\_1}$ if $y \ge c_1 - \varepsilon$, and to $\mathrm{ABSTAIN\_NO\_RULE}$ within the ambiguity gap $(c_0 + \varepsilon, c_1 - \varepsilon)$. If a segment of length $L$ is covered by $N$ cells of width $\mathrm{cellWidth}$, with $N \ge 0$, $\mathrm{cellWidth} \le 2\varepsilon$, and $L \le N \cdot \mathrm{cellWidth}$, then $L \le N \cdot (2\varepsilon)$.

### 1.3 Admitted Structural Imports
- **Admitted**: Rational 1D intervals and dyadic subdivision bounds.

### 1.4 Governing Obligation
Establish soundness of thickened classification, absence of false verdicts, and dyadic covering bound.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Soundness of thickened decision boundaries and absence of false positive classifications under measurement noise.
2. **What it does not support**: Binary decision without abstention in overlapping measurement zones.
3. **The narrowest defensible claim**: Thickened affine classification avoids false verdicts by emitting abstention in the boundary zone.
4. **The next test needed**: Evaluate classification on boundary points $y = c_0 + arepsilon$ and $y = c_1 - arepsilon$.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch6`
- **Source File**: `fm/lean/WitnessedDifference/WdpBatch6.lean`
- **Replay Receipt**: `fm/lean/ProofChecks/WitnessedDifference/WdpBatch6Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch6.thickened_affine_cell_soundness`
- `WitnessedDifference.WdpBatch6.thickened_affine_boundary_abstains`
- `WitnessedDifference.WdpBatch6.thickened_affine_no_false_verdict`
- `WitnessedDifference.WdpBatch6.thickened_affine_dyadic_covering_bound`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch6` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/discrete_gauge_and_topology.py`
- **Function**: `classify_thickened_affine`

### 3.2 Algorithmic Complexity
Interval comparison in $O(1)$ rational operations.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Emitting DECIDE_0 when true state is 1 within the sound margin refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Evaluating point in ambiguity zone asserts ABSTAIN_NO_RULE verdict.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_discrete_gauge_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0558
- **Outgoing Downstream Nodes**: TFQ-0585
