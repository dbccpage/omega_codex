# [TFQ-0587] wdp-meron-spacetime-limit

> **Stage**: `WDP` | **Status**: `PROVED_LEAN`  
> **UUID**: `97628ffc-b085-5f6d-8ceb-4b21e4d0deb3`  
> **Parent Derivation**: [TFQ-0586](tfq_0586_wdp_meron_m5_toric_noise_repair.md)

---

## 1. Abstract & Formal Statement

Periodic full-Fock U=t chain spacetime response synthesis: connect finite-volume occupation-basis signed SQL history sums to continuum Euclidean response functions without substituting an unrestricted spin trace.

### Governing Obligation
Complete the open spacetime response derivation in meron_spacetime_proof.md once Targets M1, M2, and M3 are discharged.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Further Prerequisites
- [TFQ-0582](tfq_0582_wdp_meron_m1_correlation_estimates.md) wdp-meron-m1-correlation-estimates
- [TFQ-0583](tfq_0583_wdp_meron_m2_cumulant_bounds.md) wdp-meron-m2-cumulant-bounds
- [TFQ-0584](tfq_0584_wdp_meron_m3_spectral_gap_bypass.md) wdp-meron-m3-spectral-gap-bypass

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> Terminal open continuum-limit node for the WDP Meron branch; meron_spacetime_proof.md is explicitly marked Status: OPEN and claims no spatial scaling limit or new Lean credit.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch13.lean::WitnessedDifference.WdpBatch13.finite_history_sum_eq_ordered_trace`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch13.lean)
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch13.lean::WitnessedDifference.WdpBatch13.signed_vs_unsigned_trace_discrepancy`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch13.lean)
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch13.lean::WitnessedDifference.WdpBatch13.wdp_meron_spacetime_finite_history_trace_and_sign_discrepancy`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch13.lean)
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch13Rep.lean::WitnessedDifference.WdpBatch13Rep.wdp_meron_spacetime_finite_history_trace_and_sign_discrepancy`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch13Rep.lean)
- `missing obligation: continuum spacetime response limit of periodic full-Fock U=t chain is open`

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `missing obligation: finite checks executed in Python (meron_spacetime_finite_checks.py)`

---

## 4. Downstream Derivations (Outgoing DAG Links)

*None (Leaf or Terminal derivation in current tree)*

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/02_requiring_derivation/open_derivations/meron_spacetime_limit/meron_spacetime_proof.md:1-9`
