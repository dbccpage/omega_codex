# [TFQ-0555] wdp-bridge-ongoing-to-window

> **Stage**: `WDP` | **Status**: `PROVED_LEAN`  
> **UUID**: `9bbf4493-1bac-5676-886a-9bd927e505f8`  
> **Parent Derivation**: [TFQ-0554](tfq_0554_wdp_genesis_bridges_ledger.md)

---

## 1. Abstract & Formal Statement

GEN-WDP-07, a conditional theorem in the bridge register, fixes a carrier and marked triples F, keeps the full directed integer table e(x, y) = M_r(x, y) − M_s(x, y) including loops and independent reverse arcs, treats raising as e ↦ e + d₀g with (d₀g)(x, y) = g(x) − g(y), and uses the marked diagnostic D_F(e)(x, y, z) = e(x, y) + e(y, z) + e(z, x). Cancellation gives D_F d₀ = 0, so D_F(e + d₀g) = D_F e even for unbalanced triples, and rationalizing reflects integer repair equality. This is a repair quotient with descending reports, not automatically cohomology: C¹/im d₀ differs from ker D_F/im d₀, a filled mark may be unbalanced, triangle reports miss loops and two-way defects, and antisymmetric simplicial coordinates need e(x, x) = 0 and e(x, y) + e(y, x) = 0. Term addition and identification can fail to respect the quotient (source 23:D4), so carrier-changing operations need new congruence proofs.

### Governing Obligation
Treat the Genesis Ongoing cancellation, raising and marked-fill data (TFQ-0483, TFQ-0484 and TFQ-0485) as a fixed-carrier repair quotient only; feeding them into the declared degree-1 window is owed and needs the zero-loop and antisymmetry hypotheses, a d₁ with d₁d₀ = 0, and congruence proofs for term addition and identification. A general carrier, an arbitrary marked family, the degree-1 window of TFQ-0004, a continuous norm, and carrier-changing term operations stay open.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `Fixed carrier and declared marked triples F from the chosen Genesis Ongoing source contexts (assumption)`

### Further Prerequisites
- [TFQ-0485](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/tfq_0485_go_h3_twin_fills_holonomy.md) go-h3-twin-fills-holonomy

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> Open. One two-vertex carrier is checked. The coboundary cancellation, the denominator reflection, the two kernel witnesses, the one-arc diagnostic, and the two-way sum are checked. A general carrier, an arbitrary marked family, the window of TFQ-0004, a continuous norm, and carrier-changing term operations stay open.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch5.lean::WitnessedDifference.WdpBatch5.antisym_excess_raising_is_coboundary`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch5.lean)
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch5.lean::WitnessedDifference.WdpBatch5.carrier_identification_breaks_same23_loop`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch5.lean)
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch5.lean::WitnessedDifference.WdpBatch5.partial_filled_kernel_strictly_larger`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch5.lean)
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch5.lean::WitnessedDifference.WdpBatch5.symmetric_excess_invisible_to_antisym`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch5.lean)
- [`lean4/Imported/WitnessedDifference/WitnessedDifference/RootGaugeNormalization.lean::normal_preserves_round_sums`](../../../lean4/Imported/WitnessedDifference/WitnessedDifference/RootGaugeNormalization.lean)
- [`lean4/PregenesisWdpBridgeOngoing.lean::cob_slots`](../../../lean4/PregenesisWdpBridgeOngoing.lean)
- [`lean4/PregenesisWdpBridgeOngoing.lean::compensated_loop_closed`](../../../lean4/PregenesisWdpBridgeOngoing.lean)
- [`lean4/PregenesisWdpBridgeOngoing.lean::compensated_loop_not_coboundary`](../../../lean4/PregenesisWdpBridgeOngoing.lean)
- [`lean4/PregenesisWdpBridgeOngoing.lean::denominator_clears`](../../../lean4/PregenesisWdpBridgeOngoing.lean)
- [`lean4/PregenesisWdpBridgeOngoing.lean::diag_after_repair`](../../../lean4/PregenesisWdpBridgeOngoing.lean)
- [`lean4/PregenesisWdpBridgeOngoing.lean::diag_on_coboundary`](../../../lean4/PregenesisWdpBridgeOngoing.lean)
- [`lean4/PregenesisWdpBridgeOngoing.lean::one_arc_diagnostic`](../../../lean4/PregenesisWdpBridgeOngoing.lean)
- [`lean4/PregenesisWdpBridgeOngoing.lean::silent_loop_closed`](../../../lean4/PregenesisWdpBridgeOngoing.lean)
- [`lean4/PregenesisWdpBridgeOngoing.lean::silent_loop_not_coboundary`](../../../lean4/PregenesisWdpBridgeOngoing.lean)
- [`lean4/PregenesisWdpBridgeOngoing.lean::two_way_difference`](../../../lean4/PregenesisWdpBridgeOngoing.lean)
- [`lean4/PregenesisWdpBridgeOngoing.lean::two_way_sum`](../../../lean4/PregenesisWdpBridgeOngoing.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `external:sha256:718c4c7d2dba17c2e8b55676b4edd2c41584c55fee175f1e129c8df01769c0bf::GenesisOngoingAdapter` (private upstream source, not in this repository)

---

## 4. Downstream Derivations (Outgoing DAG Links)

*None (Leaf or Terminal derivation in current tree)*

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_to_wdp_derivation_programme.md:147-170`
  - `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_ongoing_fixed_carrier_bridge.md:26-36`
  - `external:sha256:a11697dcdf5788b476d5c2e541b635a81c03e665684f69bd260bc463a03ee458:116-137`
  - `dag/derivations/independent/pgw-wdp-bridge-ongoing-to-window.md:5`
  - `dag/derivations/evidence/lean_receipts/campaign_pgw-wdp-bridge-ongoing-to-window_lean_replay.json:6`
