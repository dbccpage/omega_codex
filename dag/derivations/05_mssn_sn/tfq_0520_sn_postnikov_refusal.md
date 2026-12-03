# [TFQ-0520] sn-postnikov-refusal

> **Stage**: `MSSN_SN` | **Status**: `PROVED_LEAN`  
> **UUID**: `e3ff16d7-f5d8-5b58-983b-34d9b2631e2b`  
> **Parent Derivation**: [TFQ-0518](tfq_0518_sn_off_image_refusal_proposal.md)

> The status above is TFQM’s source classification. [Omega migration record](../integration/tfqm/stage_05_records.md)

---

## 1. Abstract & Formal Statement

The construction index n of S(n) is distinct from Postnikov depth j. For j ≥ 0 the Postnikov truncations of a fixed space preserve π₀, so an empty space followed by a point cannot be two truncations of one space. If a topological realization ρ is supplied, its tower at fixed n is written P_j(ρ(S(n))) with its own hypotheses, and growth across n stays a separate construction that needs its own maps and preservation proofs. The combined paper lists S(n) is automatically a Postnikov tower among withdrawn inferences, and ledger row WDP-P001-017 withdraws automatic Postnikov structure.

### Governing Obligation
Index any Postnikov tower as P_j(ρ(S(n))) for a supplied realization ρ, and refuse to read the stage sequence S(n) as successive truncations of one space.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `A topological realization ρ of S(n) with preservation maps, which the source does not supply (assumption)`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> This refuses the identification of S(n) with a Postnikov tower; it constructs no realization ρ and no Postnikov tower of one, and the withdrawn WDP-P001-017 row is not reactivated.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch8.lean::WitnessedDifference.WdpBatch8.postnikov_preserves_pi0_refutes_sn_tower`](../../../atlas/archive/001_witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch8.lean)
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch8.lean::WitnessedDifference.WdpBatch8.sn_stage_and_postnikov_depth_independent`](../../../atlas/archive/001_witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch8.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `missing obligation: no Rust check of Postnikov truncations`

---

## 4. Downstream Derivations (Outgoing DAG Links)

*None (Leaf or Terminal derivation in current tree)*

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - [Source-edition lines 721](https://github.com/dbccpage/omega_codex/blob/290860dae46550b83032aef2add49f019ffae328/atlas/archive/010_pregenesis_to_minimal_symbol_systems/paper.md#L721)
  - `external:sha256:7cd90f66662c2628f0fcc5d8fb3154cfa6b0c4274de439fb73be21b2eb5673f7:106-109`
  - [Source-edition ledger, line 23](https://github.com/dbccpage/omega_codex/blob/290860dae46550b83032aef2add49f019ffae328/atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/paper_claim_ledger.md#L23)
