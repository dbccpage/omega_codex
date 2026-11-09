---
id: "TFQ-0536"
code: "PGW-WDP-FAILED-SAMENESS"
title: "wdp-failed-sameness"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "61c77f02-bd23-5f87-afe7-7d7010ba31b3"
parents:
  - "TFQ-0360"
children:
  - "TFQ-0538"
  - "TFQ-0540"
ledger_rows:
  - "WDP-CH01-P01"
lean_module: "WitnessedDifference.WdpBatch2"
lean_theorems:
  - "WitnessedDifference.WdpBatch2.failed_sameness_not_interchangeable"
  - "WitnessedDifference.WdpBatch2.failed_sameness_is_local"
  - "WitnessedDifference.WdpBatch2.failed_sameness_supplies_no_order"
  - "WitnessedDifference.WdpBatch2.algebraic_difference_separation"
python_oracle: "code/python/src/wdp/sameness_and_refinement.py"
test_tiers:
  unit: "code/python/tests/unit/test_sameness_and_refinement_unit.py"
  integration: "code/python/tests/integration/test_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_tier4_real_world_scenarios.py"
  mutation: "code/python/tests/mutation/test_adversarial_boundary_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0536] wdp-failed-sameness

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `61c77f02-bd23-5f87-afe7-7d7010ba31b3`  
> **Parent Derivation(s)**: TFQ-0360  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch2` (`lean4/WitnessedDifference/WdpBatch2.lean`)  
> **Python Mechanization**: `code/python/src/wdp/sameness_and_refinement.py` (`verify_failed_sameness_properties`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Distinguishing two presentations does not presuppose an ambient vector space or coordinate metric. Distinction originates at the level of declared comparison predicates.

### 1.2 Formal Mathematical Statement
Let $\mathcal{P}$ be a finite set of presentations and let $K$ be a declared comparison family with sameness predicate $\mathrm{Same}_K : \mathcal{P} \times \mathcal{P} \to \{0, 1\}$. Two presentations $p, q \in \mathcal{P}$ are interchangeable under $K$ if $\forall r \in \mathcal{P}, \mathrm{Same}_K(p, r) = \mathrm{Same}_K(q, r) \wedge \mathrm{Same}_K(r, p) = \mathrm{Same}_K(r, q)$. When $\mathrm{Same}_K(p, q) = 0$, $p$ and $q$ are not interchangeable under $K$.

### 1.3 Admitted Structural Imports
- **Admitted**: Declared comparison family $K$ and sameness predicate $\mathrm{Same}_K$ on finite presentation set $\mathcal{P}$.

### 1.4 Governing Obligation
Report a failed declared comparison as non-interchangeability under that comparison only, and do not encode it as a difference $p - q$ without first admitting an abelian group carrier.

### 1.5 Claim Hygiene Scope
1. **What it supports**: A localized predicate-level distinction without ordering or metric embedding.
2. **What it does not support**: Any claim that failed sameness orders presentations, applies outside $K$, or yields an algebraic subtraction $p - q$.
3. **The narrowest defensible claim**: $\mathrm{Same}_K(p, q) = 0$ implies $p$ and $q$ are non-interchangeable under family $K$ and $p 
e q$.
4. **The next test needed**: Check behavior under comparison family substitution and evaluate against non-symmetric relations in mutation tests.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch2`
- **Source File**: `lean4/WitnessedDifference/WdpBatch2.lean`
- **Replay Receipt**: `lean4/WitnessedDifference/WdpBatch2Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch2.failed_sameness_not_interchangeable`
- `WitnessedDifference.WdpBatch2.failed_sameness_is_local`
- `WitnessedDifference.WdpBatch2.failed_sameness_supplies_no_order`
- `WitnessedDifference.WdpBatch2.algebraic_difference_separation`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch2` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/sameness_and_refinement.py`
- **Function**: `verify_failed_sameness_properties`

### 3.2 Algorithmic Complexity
Time $O(|\mathcal{P}|)$ to evaluate interchangeability across carrier set; Space $O(1)$ auxiliary storage.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Exhibiting two presentations with $\mathrm{Same}_K(p, q) = 0$ that remain interchangeable across all $r \in \mathcal{P}$ refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Passing an asymmetric relation where $\mathrm{Same}_K(p, q) \ne \mathrm{Same}_K(q, p)$ to verify symmetric absence-of-order check detects asymmetry.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_sameness_and_refinement_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0360
- **Outgoing Downstream Nodes**: TFQ-0538, TFQ-0540
