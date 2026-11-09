---
id: "TFQ-1026"
code: "FQ-IMPL-WDP-AMPLITUDE-BRIDGE"
title: "fq-impl-wdp-amplitude-bridge"
stage: "06_wdp"
status: "COMPUTATIONAL_CONTROL"
uuid: "4d1a57cd-1d47-594f-9462-b64f8e6aedaa"
parents:
  - "TFQ-0580"
  - "TFQ-1027"
children:
  - "TFQ-0293"
ledger_rows:
  - "WDP-CH03-B01"
lean_module: "WitnessedDifference.WdpBatch4"
lean_theorems:
  - "WitnessedDifference.WdpBatch4.pythagorean_phase_unit_norm"
  - "WitnessedDifference.WdpBatch4.triangle_holonomy_coboundary_invariant"
  - "WitnessedDifference.WdpBatch4.readout_quadratic_phase_invariant"
  - "WitnessedDifference.WdpBatch4.gintPow34_mod5"
  - "WitnessedDifference.WdpBatch4.gintPow34_im_ne_zero"
python_oracle: "code/python/src/wdp/quantum_foundations.py"
test_tiers:
  unit: "code/python/tests/unit/test_quantum_foundations_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-1026] fq-impl-wdp-amplitude-bridge

> **Stage**: `06_wdp` | **Status**: `COMPUTATIONAL_CONTROL`  
> **UUID**: `4d1a57cd-1d47-594f-9462-b64f8e6aedaa`  
> **Parent Derivation(s)**: TFQ-0580, TFQ-1027  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch4` (`lean4/WitnessedDifference/WdpBatch4.lean`)  
> **Python Mechanization**: `code/python/src/wdp/quantum_foundations.py` (`pythagorean_phase_unit`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
To circumvent the $\sqrt{2}$ obstruction, an exact rational amplitude bridge is constructed using Pythagorean phase units.

### 1.2 Formal Mathematical Statement
The Pythagorean phase $u = (3 + 4i)/5 \in \mathbb{Q}(i)$ has exact unit norm: $|u|^2 = (3/5)^2 + (4/5)^2 = 1$. The powers $u^n$ generate an infinite non-torsion subgroup ($u^n \ne 1$ for all $n \ge 1$), established by induction modulo 5 where $(3+4i)^n \not\equiv 1 \pmod 5$. Quadratic state readouts are invariant under global phase shifts $z \mapsto u z$, while separating interference terms.

### 1.3 Admitted Structural Imports
- **Admitted**: Gaussian rational field $\mathbb{Q}(i)$ and integer arithmetic modulo 5.

### 1.4 Governing Obligation
Establish unit norm, infinite cyclic order, and phase-invariance of quadratic readouts for Pythagorean units.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact unit-norm phase rotations over $\mathbb{Q}(i)$ without irrational roots.
2. **What it does not support**: Dense coverage of the continuous circle $U(1)$ by a single cyclic generator.
3. **The narrowest defensible claim**: The Pythagorean unit $u = (3+4i)/5$ generates an infinite non-torsion subgroup of exact unit norm in $\mathbb{Q}(i)$.
4. **The next test needed**: Compute phase holonomy across closed loops in finite networks with Pythagorean edge weights.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch4`
- **Source File**: `lean4/WitnessedDifference/WdpBatch4.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch4Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch4.pythagorean_phase_unit_norm`
- `WitnessedDifference.WdpBatch4.triangle_holonomy_coboundary_invariant`
- `WitnessedDifference.WdpBatch4.readout_quadratic_phase_invariant`
- `WitnessedDifference.WdpBatch4.gintPow34_mod5`
- `WitnessedDifference.WdpBatch4.gintPow34_im_ne_zero`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch4` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/quantum_foundations.py`
- **Function**: `pythagorean_phase_unit`

### 3.2 Algorithmic Complexity
Gaussian rational multiplication in $O(1)$ operations.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Finding an integer exponent $n \ge 1$ such that $u^n = 1$ refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Evaluating $(3+4i)^n \pmod 5$ asserting non-trivial imaginary component.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_quantum_foundations_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0580, TFQ-1027
- **Outgoing Downstream Nodes**: TFQ-0293
