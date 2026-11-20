---
id: "TFQ-0003"
code: "PGW-FO-CARRIER-SIGNATURE"
title: "finite-obstruction-calculus-on-a-declared-carrier"
stage: "03_finite_obstruction"
status: "OPEN_OBLIGATION"
uuid: "da17a26b-624d-5a88-9183-1ef5a3ddf622"
parents:
  - "TFQ-0002"
children:
  - "TFQ-0319"
  - "TFQ-0600"
ledger_rows:
  - "FO-S000-01"
lean_module: "ProjectionObstruction.DualWitness.ZeroGap"
lean_theorems:
  - "ProjectionObstruction.DualWitness.zero_gap_identity"
  - "ProjectionObstruction.DualWitness.certificate_optimality"
  - "ProjectionObstruction.DualWitness.triangle_witness_is_cocycle"
  - "ProjectionObstruction.DualWitness.triangle_weak_duality"
  - "ProjectionObstruction.DualWitness.triangle_certificate_optimal"
rust_oracle: "code/rust/src/po/core_types.rs"
test_tiers:
  unit: "code/rust/tests/port/po/unit.rs"
  integration: "code/rust/tests/port/po/integration.rs"
  e2e: "code/rust/tests/port/po/e2e.rs"
  mutation: "code/rust/tests/port/po/mutation.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0003] finite-obstruction-calculus-on-a-declared-carrier

The [TFQM two-complex crosswalk](../integration/tfqm/stage_03_finite_obstruction.md)
identifies the Lean proof and executable Rust cases for the unit-weight triangle
of mass 2 and unfilled four-cycle of mass 1. The original `ZeroGap` module
below uses a cyclic triangle with unit circulation.

> **Stage**: `03_finite_obstruction` | **Status**: `OPEN_OBLIGATION`  
> **UUID**: `da17a26b-624d-5a88-9183-1ef5a3ddf622`  
> **Parent Derivation(s)**: TFQ-0002  
> **Lean 4 Correspondence**: `ProjectionObstruction.DualWitness.ZeroGap` (`lean4/ProjectionObstruction/DualWitness/ZeroGap.lean`)  
> **Rust Mechanization**: [Integer signature](../../../code/rust/src/po/finite_signature.rs) · [Exact parity tests](../../../code/rust/tests/port/po/finite_signature.rs)

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Finite sets, typed distinction steps, combinatorial coboundaries, and finite witness functionals on a declared carrier.

### 1.2 Formal Mathematical Statement
With unit edge weights, minimize the sum of absolute residuals over integer vertex gauges. The filled triangle has edges `(01, 12, 02)` and cochain `(1, 1, 0)`. Its minimum is 2 and its absolute face charge is 2. The unfilled four-cycle has edges `(01, 12, 23, 30)` and cochain `(1, 0, 0, 0)`. Its minimum is 1 and its face charge is zero. The Rust fixtures independently check both minima with the exact rational solver and its certificate verifier.

### 1.3 Admitted Structural Imports
- **Terms**: Declared vertices and oriented incidences, integer edge cochains and vertex gauges, and unit edge weights. The rational solver is used for the comparison.

### 1.4 Governing Obligation
State the finite obstruction signature on a declared discrete carrier with cross-language exact rational mechanization.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact quotient obstruction distance evaluations on finite simplicial complexes under rational arithmetic.
2. **What it does not support**: Continuous manifold limits, smooth differential forms, or infinite Hilbert spaces.
3. **The narrowest defensible claim**: The specified triangle and unfilled four-cycle cochains have exact minima 2 and 1.
4. **The next test needed**: Evaluate obstruction distance across non-planar graphs of higher chromatic index.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `ProjectionObstruction.DualWitness.ZeroGap`
- **Source File**: `lean4/ProjectionObstruction/DualWitness/ZeroGap.lean`

### 2.2 Primary Declarations & Theorems
- `ProjectionObstruction.DualWitness.zero_gap_identity`
- `ProjectionObstruction.DualWitness.certificate_optimality`
- `ProjectionObstruction.DualWitness.triangle_certificate_optimal`

### 2.3 Proofs of the two exact minima

[TwoComplexes.lean](../../../lean4/ProjectionObstruction/DualWitness/ZeroGap/TwoComplexes.lean) proves the triangle bounds in `phi1_lower` and `phi1_attained`, and the cycle bounds in `phi1Cycle_lower` and `phi1Cycle_attained`. The [replay receipt](../integration/tfqm/two_complexes_replay.json) records each theorem's axiom dependencies. The earlier `ZeroGap` receipt applies to its own unit-circulation triangle and general certificate interface.

---

## §3. Computational checks

[FiniteSignature](../../../code/rust/src/po/finite_signature.rs) computes the triangle charge and the cycle circulation using arbitrary-precision integers. The fixtures also check the exact rational certificate and orientation conversion. The closed formulas visit each edge of the stated complex. Their arithmetic cost depends on operand size.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Any valid coboundary shift altering the evaluated quotient distance refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Corrupted non-exact cochain claiming zero obstruction distance.

### 4.3 Test Suite Integration

[Run the finite signature checks](../../../code/rust/tests/port/po/finite_signature.rs) with `cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test port_po tfqm_`. The tests cover exact evaluation, a bounded gauge box, the zero cochain, and the zero-mass positive-charge refusal.

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0002
- **Outgoing Downstream Nodes**: TFQ-0319, TFQ-0600
