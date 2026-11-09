---
id: "TFQ-0590"
code: "PGW-WDP-MEASUREMENT-CALIBRATION"
title: "wdp-ch13-measurement-typed-extension-calibration"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "3169d9fd-f036-5016-a294-82e201be7403"
parents:
  - "TFQ-0589"
children:
  - "TFQ-0591"
ledger_rows:
  - "WDP-CH13-D01"
lean_module: "WitnessedDifference.Measurement"
lean_theorems:
  - "WitnessedDifference.MeasurementPacket.calibration_chain_nonempty"
  - "WitnessedDifference.MeasurementPacket.every_calibration_step_documented"
python_oracle: "code/python/src/wdp/chapters/ch13_measurement_extension.py"
test_tiers:
  unit: "code/python/tests/unit/test_canonical_chapters_12_to_17_unit.py"
  integration: "code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_chapter_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0590] wdp-ch13-measurement-typed-extension-calibration

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `3169d9fd-f036-5016-a294-82e201be7403`  
> **Parent Derivation(s)**: TFQ-0589  
> **Lean 4 Correspondence**: `WitnessedDifference.Measurement` (`lean4/WitnessedDifference/Measurement.lean`)  
> **Python Mechanization**: `code/python/src/wdp/chapters/ch13_measurement_extension.py` (`evaluate_ch13`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Measurement extends observation by binding reports to documented calibration standards and uncertainty intervals.

### 1.2 Formal Mathematical Statement
A measurement packet $(v, [v - \epsilon, v + \epsilon], \mathcal{C})$ consists of a nominal rational readout $v$, a non-negative uncertainty radius $\epsilon \in \mathbb{Q}_{\ge 0}$, and a non-empty calibration chain $\mathcal{C}$. Affine multi-stage calibrations compose via radius recurrence $r_{k+1} = (|a_k| + \alpha_k) r_k + \alpha_k |x_k| + \beta_k + \eta_k$.

### 1.3 Admitted Structural Imports
- **Admitted**: Rational interval arithmetic and calibration recurrence relations.

### 1.4 Governing Obligation
Require every reported measurement to carry explicit uncertainty and calibration provenance.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact rational uncertainty propagation across affine calibration chains.
2. **What it does not support**: Pointwise infinite-precision observables without experimental error.
3. **The narrowest defensible claim**: A measurement packet without a non-empty calibration chain is refused fail-closed.
4. **The next test needed**: Evaluating multi-instrument calibration composition on resistor divider networks.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.Measurement`
- **Source File**: `lean4/WitnessedDifference/Measurement.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.MeasurementPacket.calibration_chain_nonempty`
- `WitnessedDifference.MeasurementPacket.every_calibration_step_documented`

### 2.3 Axiom Audit & Proof Tactics
All theorems compile cleanly under standard foundations (`propext`, `Quot.sound`, `Classical.choice`) with zero unproven placeholders (`sorry`). Proof tactics rely on constructive case analysis, discrete arithmetic (`omega`, `decide`), and induction over finite carriers.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/chapters/ch13_measurement_extension.py`
- **Function**: `evaluate_ch13`

### 3.2 Algorithmic Complexity
Time $O(|\mathcal{C}|)$ affine composition; Space $O(1)$ interval state.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Admitting a measurement packet with negative uncertainty or empty calibration refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Passing corrupted calibration step with zero division asserting immediate refusal.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_canonical_chapters_12_to_17_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_canonical_chapters_lean_receipt_parity.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_chapter_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0589
- **Outgoing Downstream Nodes**: TFQ-0591
