---
id: "TFQ-0357"
code: "L1-WDP-CH08-C01-REPLICA-L1"
title: "record-replica-extensivity-as-a-reason-l1-appears"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "e539275b-9f8c-5840-8f4d-f4adab3eeb1b"
parents:
  - "TFQ-0349"
children:
  - "TFQ-0581"
ledger_rows:
  - "WDP-CH05-R01"
lean_module: "WitnessedDifference.WdpBatch5"
lean_theorems:
  - "WitnessedDifference.WdpBatch5.l1_and_l2sq_disjoint_replica_additive"
  - "WitnessedDifference.WdpBatch5.l1_degree_one_homogeneous"
  - "WitnessedDifference.WdpBatch5.l2sq_fails_degree_one_homogeneity"
  - "WitnessedDifference.WdpBatch5.unsquared_l2_fails_disjoint_additivity"
rust_oracle: "code/rust/src/wdp/quantum_foundations.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0357] record-replica-extensivity-as-a-reason-l1-appears

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `e539275b-9f8c-5840-8f4d-f4adab3eeb1b`  
> **Parent Derivation(s)**: TFQ-0349  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch5` (`fm/lean/WitnessedDifference/WdpBatch5.lean`)  
> **Python Mechanization**: `code/python/src/wdp/quantum_foundations.py` (`verify_replica_l1_vs_l2sq_additivity`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Extensivity across disjoint replicas gives the weighted L1 gauges: a gauge with disjoint additivity and degree-1 homogeneity on each axis is a weighted L1, and it is the unweighted L1 when every unit vector has gauge 1 (DER-11040). The text of this node before 2026-11-17 said the two properties isolate L1 as the one such norm; its Lean file does not state that.

### 1.2 Formal Mathematical Statement
For disjointly supported cochains $x, y$, both weighted $\ell^1$ and squared $\ell^2$ satisfy disjoint replica additivity: $\|x + y\| = \|x\| + \|y\|$. However, degree-1 positive homogeneity under scalar scaling ($\|c x\| = c \|x\|$ for $c > 0$) holds for $\ell^1$ and fails for squared $\ell^2$ ($\|c x\|_2^2 = c^2 \|x\|_2^2$). Unsquared $\ell^2$ fails disjoint additivity: $\sqrt{a^2 + b^2} \ne a + b$ for $a, b > 0$.

### 1.3 Admitted Structural Imports
- **Admitted**: Rational vector spaces with $\ell^1$, unsquared $\ell^2$, and squared $\ell^2$ norms.

### 1.4 Governing Obligation
Establish disjoint replica additivity and degree-1 positive homogeneity separation between L1 and L2.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Axiomatic characterization separating L1 from squared L2 and unsquared L2 via replica additivity and scaling.
2. **What it does not support**: That the unweighted L1 is the only gauge with both properties: every weighted L1 has them (DER-11040).
3. **The narrowest defensible claim**: L1 satisfies disjoint additivity and degree-1 homogeneity; squared L2 violates scaling and unsquared L2 violates disjoint additivity.
4. **The next test needed**: Evaluate replica scaling across tensor power combinations of discrete states.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch5`
- **Source File**: `fm/lean/WitnessedDifference/WdpBatch5.lean`
- **Replay Receipt**: `fm/lean/ProofChecks/WitnessedDifference/WdpBatch5Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch5.l1_and_l2sq_disjoint_replica_additive`
- `WitnessedDifference.WdpBatch5.l1_degree_one_homogeneous`
- `WitnessedDifference.WdpBatch5.l2sq_fails_degree_one_homogeneity`
- `WitnessedDifference.WdpBatch5.unsquared_l2_fails_disjoint_additivity`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch5` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/quantum_foundations.py`
- **Function**: `verify_replica_l1_vs_l2sq_additivity`

### 3.2 Algorithmic Complexity
Norm evaluation in $O(|E|)$ rational arithmetic operations.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Demonstrating that unsquared L2 satisfies disjoint additivity on positive vectors refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Asserting $\|c x\|_2^2 = c \|x\|_2^2$ for $c=2, x=1$ fails closed ($4 
e 2$).

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_quantum_foundations_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0349
- **Outgoing Downstream Nodes**: TFQ-0581
