# [TFQ-0571] wdp-out-1-sharp-observer-completion

> **Stage**: `WDP` | **Status**: `PROVED_LEAN`  
> **UUID**: `119be2b2-5fc1-5959-9a23-5786145b9d39`  
> **Parent Derivation**: [TFQ-0570](tfq_0570_wdp_bridge_o05_authorization_firewall.md)

---

## 1. Abstract & Formal Statement

Outstanding Derivation Target 1 (GEN-WDP-70): when realization image R and repair subspace B_1 differ, minimum observer row completion over Q requires dim(R intersect B_1) - dim(R intersect B_1 intersect ker O_0) added rows.

### Governing Obligation
Mechanize the sharp subspace-dimension row-count formula GEN-WDP-70 in Lean 4 and construct native repair realizations beyond linear quotient witnesses.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Further Prerequisites
- [TFQ-0567](tfq_0567_wdp_bridge_o02_observer_repair.md) wdp-bridge-o02-observer-repair

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> Mechanized in Lean 4 (sharp_observer_completion_formula_gen_wdp_70, equal_image_regime_reduction, and native_repair_realization_iff_preimage in WdpBatch2.lean) and checked in Python exact_linear.py.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch2.lean::WitnessedDifference.WdpBatch2.equal_image_regime_reduction`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch2.lean)
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch2.lean::WitnessedDifference.WdpBatch2.native_repair_realization_iff_preimage`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch2.lean)
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch2.lean::WitnessedDifference.WdpBatch2.sharp_observer_completion_formula_gen_wdp_70`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch2.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `missing obligation: checked in Python exact rational linear algebra`

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0572](tfq_0572_wdp_out_2_guarded_swap_coherence.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/02_requiring_derivation/five_outstanding_derivations.md:11-16`
  - `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md:81`
