# [TFQ-0538] wdp-quotient-defect-root-p

> **Stage**: `WDP` | **Status**: `DEFINITION`  
> **UUID**: `880d7ad8-af13-55eb-b1d2-a2173f6b1a46`  
> **Parent Derivation**: [TFQ-0536](tfq_0536_wdp_failed_sameness.md)

---

## 1. Abstract & Formal Statement

Root P, the evaluation layer: with V a finite-dimensional real space of defects, A a finite-dimensional space of repairs, d: A → V a linear repair map, δ ∈ V an exhibited defect and J a declared seminorm or cost, the quotient defect is Φ_J([δ]) = inf_{α ∈ A} J(δ − dα), where [δ] is the coset of δ modulo im d. The expression is not primitive: it imports a linear carrier, a repair map and a cost, each declared rather than derived. Root P presupposes Root W, the admitted cut with its witnessed irreflexive relation, as carrier and never substitutes for it. This infimum over repairs is the quantity WDP later writes Φ₁.

### Governing Obligation
Compute Φ_J as the infimum of J(δ − dα) over the declared repair space, record V, A, d and J as inputs, and never evaluate J on a single representative in its place.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `Declared defect space V, repair space A, linear repair map d and cost J (assumption)`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> A declared construction, not a theorem; it derives none of the carrier, repair map or cost from the admitted cut, and Φ_J([δ]) equals J(δ) or ‖d₀δ‖₁ only where that value is shown to be the infimum.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/Imported/WitnessedDifference/WitnessedDifference/Obstruction.lean::Q1`](../../../lean4/Imported/WitnessedDifference/WitnessedDifference/Obstruction.lean)
- [`lean4/Imported/WitnessedDifference/WitnessedDifference/Obstruction.lean::Repair`](../../../lean4/Imported/WitnessedDifference/WitnessedDifference/Obstruction.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `external:sha256:67f95afb329218e2db037b98e7b7d632e0ee073156f58a6c3b03ff9a386b4702::solve_exact_potential_weighted` (private upstream source, not in this repository)

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0539](tfq_0539_wdp_seven_witness_roles.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - `atlas/finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme.md:543-557`
  - `atlas/finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme.md:559-564`
  - `external:sha256:a3928cbb59159e343cc8ec518c3015f08d59955caa77d0e07f6e4428202a863f:60-76`
