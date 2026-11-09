---
id: "TFQ-0609"
code: "PGW-PO-000-SHORT-TIME-BOUND"
title: "po000-short-time-two-site-defect-lower-bound"
stage: "03_finite_obstruction"
status: "PROVED_LEAN"
uuid: "af52b6c1-5a2a-5ddf-93b5-c6a1300fd5b6"
parents:
  - "TFQ-0600"
children:
  []
ledger_rows:
  - "PO000-T51"
lean_module: "ProjectionObstruction.Factorization.ShortTimeJets"
lean_theorems:
  - "ProjectionObstruction.Factorization.first_remainder"
  - "ProjectionObstruction.Factorization.integral_remainder_normalization"
  - "ProjectionObstruction.Factorization.short_time_two_site_defect_lower_bound"
  - "ProjectionObstruction.Factorization.short_time_two_site_defect_positive_window"
  - "ProjectionObstruction.Factorization.leibniz_correlation_second_deriv_bound"
  - "ProjectionObstruction.Factorization.hamiltonian_taylor_remainder_norm_bound"
  - "ProjectionObstruction.Factorization.hamiltonian_model_discharges_remainder_envelope"
  - "ProjectionObstruction.Factorization.hamiltonian_trace_defect_lower_bound"
  - "ProjectionObstruction.Factorization.hamiltonian_trace_defect_positive_window"
  - "ProjectionObstruction.Factorization.concrete_commutators_non_zero"
  - "ProjectionObstruction.Factorization.concrete_hamiltonian_defect_certified"
  - "ProjectionObstruction.Factorization.Mat4x4.norm1_kron"
  - "ProjectionObstruction.Factorization.Mat4x4.partialTrace_kron_unit_trace"
  - "ProjectionObstruction.Factorization.Mat4x4.correlationDefectOp_kron_unit_trace"
  - "ProjectionObstruction.Factorization.Mat4x4.kron_cross_velocity_norm_bound"
  - "ProjectionObstruction.Factorization.Mat4x4.kron_marginal_second_deriv_norm_bounds"
  - "ProjectionObstruction.Factorization.concrete_4x4_kronecker_partial_trace_witness"
  - "ProjectionObstruction.Factorization.concrete_4x4_hamiltonian_defect_certified"
  - "ProjectionObstruction.Factorization.nSitePartialTraceExceptPair_unit_trace"
  - "ProjectionObstruction.Factorization.nSiteCorrelationDefect_unit_trace"
  - "ProjectionObstruction.Factorization.Mat8x8.norm1_partialTraceExceptPair_le"
  - "ProjectionObstruction.Factorization.Mat8x8.partialTraceExceptPair_kron3_unit_trace"
  - "ProjectionObstruction.Factorization.edge_degree_eq_vertex_degree_sum_sub_two"
  - "ProjectionObstruction.Factorization.graph_degree_factor_eq_two_mul_deg_sub_two"
  - "ProjectionObstruction.Factorization.multi_edge_adjacent_commutator_degree_factor_bound"
  - "ProjectionObstruction.Factorization.concrete_8x8_multi_edge_partial_trace_and_degree_witness"
  - "ProjectionObstruction.Factorization.concrete_8x8_multi_edge_defect_certified"
python_oracle: "code/python/src/po/caqd.py"
test_tiers:
  unit: "code/python/tests/unit/test_po_core_unit.py"
  integration: "code/python/tests/integration/test_po_lean_receipt_replay.py"
  e2e: "code/python/tests/e2e/test_e2e_po000_full_lifecycle.py"
  mutation: "code/python/tests/mutation/test_adversarial_float_firewall_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0609] po000-short-time-two-site-defect-lower-bound

> **Stage**: `03_finite_obstruction` | **Status**: `PROVED_LEAN`  
> **UUID**: `af52b6c1-5a2a-5ddf-93b5-c6a1300fd5b6`  
> **Parent Derivation(s)**: TFQ-0600  
> **Lean 4 Correspondence**: `ProjectionObstruction.Factorization.ShortTimeJets` (`lean4/ProjectionObstruction/Factorization/ShortTimeJets.lean`)  
> **Python Mechanization**: `code/python/src/po/caqd.py` (`certify_hamiltonian_short_time_defect`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Short-time two-site trace defect lower bound, operator-valued Taylor remainder assembly, and concrete $2\times 2$ and $4\times 4$ two-qubit Kronecker tensor-product ($\rho_a \otimes \rho_b$) and partial-trace ($\mathrm{Tr}_a, \mathrm{Tr}_b$) Hamiltonian trace-defect models (Theorem 5.1 of Paper PO-000).

### 1.2 Formal Mathematical Statement
In an operator-valued short-time model (`OperatorTraceNormSpace`, `HamiltonianTraceDefectModel`) with reduced-state commutator derivative bounds $\|\ddot{\rho}_{ab}\|_1 \le 24 g^2$, $\|\ddot{\rho}_a\|_1 \le 8 g^2$, $\|\ddot{\rho}_b\|_1 \le 8 g^2$, and $\|\dot{\rho}_a \otimes \dot{\rho}_b\|_1 \le 4 g^2$, the Leibniz correlation second derivative $F_e'' = \ddot{\rho}_{ab} - (\ddot{\rho}_a + 2 \dot{\rho}_a \otimes \dot{\rho}_b + \ddot{\rho}_b)$ satisfies $\|F_e''\|_1 \le 48 g^2 = 2(\mathrm{remainderFactor}\ 1)g^2$ (`leibniz_correlation_second_deriv_bound`), and the second-order Taylor remainder satisfies $\|R_2(t)\|_1 \le 24 g^2 t^2$ (`hamiltonian_taylor_remainder_norm_bound`). Via the trace-norm reverse triangle inequality on $F_e(t) = t V_1 + R_2(t)$, every `HamiltonianTraceDefectModel` discharges the Taylor remainder envelope premise (`hamiltonian_model_discharges_remainder_envelope`) of `short_time_two_site_defect_lower_bound`, establishing $D_e(t) \ge \nu_e t - 24 g^2 t^2$ (`hamiltonian_trace_defect_lower_bound`) and $D_e(t) > 0$ when $24 g^2 t^2 < \nu_e t$ (`hamiltonian_trace_defect_positive_window`). On the explicit $4\times 4$ two-qubit carrier (`Mat4x4`, `mat4x4Space`), the Kronecker product $\rho_a \otimes \rho_b$ (`Mat4x4.kron`) and partial-trace maps $\mathrm{Tr}_a, \mathrm{Tr}_b$ (`partialTraceA`, `partialTraceB`) satisfy norm multiplicativity $\|A \otimes B\|_1 = \|A\|_1 \|B\|_1$ (`norm1_kron`), partial-trace contractivity (`norm1_partialTraceA_le`, `norm1_partialTraceB_le`), unit-trace marginal recovery $\mathrm{Tr}_b(\rho_a \otimes \rho_b) = \rho_a, \mathrm{Tr}_a(\rho_a \otimes \rho_b) = \rho_b$ (`partialTrace_kron_unit_trace`), vanishing initial correlation defect on factorized states (`correlationDefectOp_kron_unit_trace`), and certification of $D_e(1) = 28 \ge 52 - 24 > 0$ on `concrete4x4HamiltonianModel` (`concrete_4x4_hamiltonian_defect_certified`).

### 1.3 Admitted Structural Imports
- **Admitted**: Second-order Taylor integral remainder inequality $2\|R_2(t)\|_1 \le \|F_e''\|_1 t^2$ and local $k$-site support commutator bounds ($2kg$ at first order, $4k(k+1)g^2$ at second order) encoded as explicit fields of `HamiltonianTraceDefectModel` and inhabited by `concreteHamiltonianModel` ($2\times 2$) and `concrete4x4HamiltonianModel` ($4\times 4$ Kronecker tensor product).

### 1.4 Governing Obligation
Verify the exact jet remainder coefficient $\mathrm{remainderFactor}\ 1 = 24$, the Leibniz second-derivative bound $\|F_e''\|_1 \le 48 g^2$, the discharge of the Taylor remainder envelope premise in `HamiltonianTraceDefectModel`, and the inhabited $2\times 2$ and $4\times 4$ two-qubit Kronecker + partial-trace instances.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact arithmetic evaluation $\mathrm{remainderFactor}\ 1 = 24$, Leibniz product-rule assembly $\|F_e''\|_1 \le 48 g^2$, operator-level discharge of the remainder envelope yielding $D_e(t) \ge \nu_e t - 24 g^2 t^2$ in `HamiltonianTraceDefectModel`, exact $4\times 4$ Kronecker norm multiplicativity $\|A \otimes B\|_1 = \|A\|_1 \|B\|_1$ and partial-trace identities ($\mathrm{Tr}_a, \mathrm{Tr}_b$), and inhabited $2\times 2$ and $4\times 4$ two-qubit Hamiltonian instances certifying $D_e(1) = 28 \ge 52 - 24 > 0$.
2. **What it does not support**: Infinite-dimensional unbounded-operator domain theory or asymptotic long-time thermalization rates.
3. **The narrowest defensible claim**: In `ProjectionObstruction.Factorization.ShortTimeJets` (`81` verified theorems), `hamiltonian_model_discharges_remainder_envelope` and `hamiltonian_trace_defect_lower_bound` discharge the conditional remainder premise of `short_time_two_site_defect_lower_bound`, and `concrete_4x4_hamiltonian_defect_certified` checks an explicit $4\times 4$ two-qubit Kronecker tensor-product and partial-trace model.
4. **The next test needed**: Extend the two-qubit Kronecker model to 3-site ($8\times 8$) connected cumulant Steiner onset carriers (`TFQ-0613`).

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.Factorization.ShortTimeJets`
- **Source File**: `lean4/ProjectionObstruction/Factorization/ShortTimeJets.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.Factorization.first_remainder`
- `ProjectionObstruction.Factorization.integral_remainder_normalization`
- `ProjectionObstruction.Factorization.short_time_two_site_defect_lower_bound`
- `ProjectionObstruction.Factorization.short_time_two_site_defect_positive_window`
- `ProjectionObstruction.Factorization.leibniz_correlation_second_deriv_bound`
- `ProjectionObstruction.Factorization.hamiltonian_taylor_remainder_norm_bound`
- `ProjectionObstruction.Factorization.hamiltonian_model_discharges_remainder_envelope`
- `ProjectionObstruction.Factorization.hamiltonian_trace_defect_lower_bound`
- `ProjectionObstruction.Factorization.hamiltonian_trace_defect_positive_window`
- `ProjectionObstruction.Factorization.Mat4x4.norm1_kron`
- `ProjectionObstruction.Factorization.Mat4x4.partialTrace_kron_unit_trace`
- `ProjectionObstruction.Factorization.Mat4x4.correlationDefectOp_kron_unit_trace`
- `ProjectionObstruction.Factorization.concrete_4x4_kronecker_partial_trace_witness`
- `ProjectionObstruction.Factorization.concrete_4x4_hamiltonian_defect_certified`

### 2.3 Axiom Audit & Proof Tactics
All declarations evaluate under standard Lean 4 foundations (`Quot.sound`, `propext`) with zero unproven placeholders (`sorry`), zero `admit`, and zero `Classical.choice`. Proofs evaluate constructively via `omega`, `decide`, or structural induction.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/po/caqd.py`
- **Callable**: `certify_hamiltonian_short_time_defect`

### 3.2 Algorithmic Complexity
O(d^3) exact rational matrix commutator, Kronecker tensor product, partial trace, and entrywise Schatten-1 norm evaluation.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Float conversion is rejected by runtime float firewalls (`require_fraction`). Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
An empirical defect falling below $\nu_e t - 24 g^2 t^2$ in a valid `HamiltonianTraceDefectModel` refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Perturbing $\ddot{\rho}_{ab}$ beyond $24 g^2$ (`RefusalCode.SCOPE_VIOLATION`) or perturbing $R_2(t)$ beyond $\frac{1}{2}\|F_e''\|_1 t^2$ (`RefusalCode.CERTIFICATE_MISMATCH`).

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_po_core_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_po_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_e2e_po000_full_lifecycle.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_float_firewall_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0600
- **Outgoing Downstream Nodes**: None (terminal node in this stage)
