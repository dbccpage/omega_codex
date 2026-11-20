# [TFQ-0573] wdp-out-3-realizable-future-observation

> **Stage**: `WDP` | **Status**: `PROVED_LEAN`  
> **UUID**: `3792e832-719b-5413-bbc3-06c0417cc849`  
> **Parent Derivation**: [TFQ-0572](tfq_0572_wdp_out_2_guarded_swap_coherence.md)

---

## 1. Abstract & Formal Statement

Outstanding Derivation Target 3 (GEN-WDP-71): in the declared eight-state future-operation table model, realizable static observation costs strictly exceed unrestricted partition costs, and adaptive two-step policies reduce average cost without reducing worst-case depth.

### Governing Obligation
Mechanize the eight-state realizable observation table theorem in Lean 4 and test dynamic vs static observation separation on larger finite carriers.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Further Prerequisites
- [TFQ-0567](tfq_0567_wdp_bridge_o02_observer_repair.md) wdp-bridge-o02-observer-repair

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> Mechanized on the declared eight-state table model in Lean 4 (obs_decoder_unique_on_nonempty and eight_state_realizable_observation_gen_wdp_71 in WdpBatch3.lean) and checked in Python observer.py.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch3.lean::WitnessedDifference.WdpBatch3.eight_state_realizable_observation_gen_wdp_71`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch3.lean)
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch3.lean::WitnessedDifference.WdpBatch3.obs_decoder_unique_on_nonempty`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch3.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `missing obligation: checked by Python table-model verifier`

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0574](tfq_0574_wdp_out_4_rejection_rule_reuse.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/02_requiring_derivation/five_outstanding_derivations.md:70-96`
  - `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md:82`
