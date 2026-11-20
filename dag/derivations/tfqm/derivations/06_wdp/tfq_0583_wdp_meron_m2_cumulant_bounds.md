# [TFQ-0583] wdp-meron-m2-cumulant-bounds

> **Stage**: `WDP` | **Status**: `PROVED_LEAN`  
> **UUID**: `a2f49f73-518a-5a59-b5fa-36639eb8335a`  
> **Parent Derivation**: [TFQ-0582](tfq_0582_wdp_meron_m1_correlation_estimates.md)

---

## 1. Abstract & Formal Statement

Meron Field-Limit Target M2: establish higher cumulant decay bounds and a declared distributional topology before asserting a Gaussian spacetime field limit.

### Governing Obligation
Prove vanishing of connected higher cumulants (order >= 3) under declared test-function smearing in the joint scaling limit.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> Open continuum-limit target; quadratic source-response convergence (GEN-WDP-29) does not control higher cumulants or select a Gaussian measure.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch13.lean::WitnessedDifference.WdpBatch13.binary_spin_fourth_cumulant_neg_two`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch13.lean)
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch13.lean::WitnessedDifference.WdpBatch13.wdp_meron_m2_scoped_fourth_cumulant_nonselection`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch13.lean)
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch13Rep.lean::WitnessedDifference.WdpBatch13Rep.wdp_meron_m2_scoped_fourth_cumulant_nonselection`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch13Rep.lean)
- `missing obligation: continuum Gaussian cumulant decay is open`

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `missing obligation: continuum cumulant topology bound is open`

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0584](tfq_0584_wdp_meron_m3_spectral_gap_bypass.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/02_requiring_derivation/meron_field_limit_derivations/README.md:28-29`
