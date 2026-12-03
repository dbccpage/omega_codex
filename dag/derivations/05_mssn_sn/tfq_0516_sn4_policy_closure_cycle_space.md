# [TFQ-0516] sn4-policy-closure-cycle-space

> **Stage**: `MSSN_SN` | **Status**: `PROVED_LEAN`  
> **UUID**: `d59a360a-630d-51f0-984b-8cd671f1f702`  
> **Parent Derivation**: [TFQ-0514](tfq_0514_sn3_cost_two_unary_mark.md)

> The status above is TFQM’s source classification. [Omega migration record](../integration/tfqm/stage_05_records.md)

---

## 1. Abstract & Formal Statement

[Eschaton claim WDP-P000-009](../../../atlas/archive/000_genesis/paper/paper_claim_ledger.md#wdp-p000-009).

S(4) applies a supplied pair-separation closure policy. The sealed source derives no object-language endogenous demand generator; under the declared policy, which reads admitted structure and automorphism orbits and issues one requirement per orbit, the fixed finite datum set reaches the all-pairs-separated fixpoint, and a closed run from an empty requirement store makes at most n(n−1)/2 rounds (closedRun_round_bound_from_empty). At that terminal state the active separation-demand set is empty, so W₄ = ∅ and s₄ = 0, while the retained history H₄ stays nonempty. A complete graph K_m records the separated pairs of m data; for m ≥ 1 it is connected with cycle-space dimension m(m−1)/2 − m + 1.

### Governing Obligation
Under the declared closure policy, reach W₄ = ∅ with H₄ retained, bound a closed run by n(n−1)/2 rounds, and compute the cycle-space dimension m(m−1)/2 − m + 1 of K_m as a graph count, not a demand count.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `Declared pair-separation closure policy of the sealed Genesis account, token-blind and isomorphism-equivariant (assumption)`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> Neither supply nor a stage number selects the policy, and there is no claim that the carrier has four data or that exactly five receipts were issued, so dual_ledger_independence_at_stage_4 (s₄ = 0, |H₄| = 5) is a table identity; K_m edges need not be admitted binary relations, and S4Orbit counts complete-graph edges without orbit search.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch7.lean::WitnessedDifference.WdpBatch7.complete_graph_cycle_rank_identity`](../../../atlas/archive/001_witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch7.lean)
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch7.lean::WitnessedDifference.WdpBatch7.sn4_terminal_demand_empty_with_retained_history`](../../../atlas/archive/001_witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch7.lean)
- [`lean4/Imported/GenesisDerivation/Derivation/Rounds.lean::closedRun_round_bound_from_empty`](../../../atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation/Rounds.lean)
- [`lean4/Imported/SymmetricGroupPresentations/SnTheorems.lean::dual_ledger_independence_at_stage_4`](../../../atlas/archive/000_genesis/001_pregenesis_mssn/lean4/SnTheorems.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `missing obligation: no Rust check of the S(4) ledger or of K_m cycle-space dimension`

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0517](tfq_0517_sn5_continuation_recorded_request.md)
- [TFQ-0522](tfq_0522_sn_e08_weighted_l1_duality.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - `atlas/archive/000_genesis/003_u1_genesis/docs/sources/genesis_source.txt:531-537`
  - `external:sha256:2e70889e739a5d0f329fc639a8a0a4b2e80e6a83d5232a9f2e92ae029c31fcca:24-27`
  - `external:sha256:2e70889e739a5d0f329fc639a8a0a4b2e80e6a83d5232a9f2e92ae029c31fcca:35-37`
