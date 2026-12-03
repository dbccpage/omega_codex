# [TFQ-0457] quotient-retention

> **Stage**: `GENESIS` | **Status**: `PROVED_LEAN`  
> **UUID**: `1c965938-7bcd-55a8-aca6-922bd643d280`  
> **Parent Derivation**: [TFQ-0456](tfq_0456_five_presentation_questions.md)

---

## 1. Abstract & Formal Statement

Let fine and coarse be equivalence relations on one set with every fine identification also a coarse one. The map [x]_fine ↦ [x]_coarse is well defined and surjective (collapseMap_surjective), injective exactly when every coarse identification also holds finely (collapseMap_injective_iff_reverse_refinement), and successive such maps compose without choosing representatives (collapseMap_compose). If a former identification fails in the finer relation, two distinct fine classes remain over one coarse class (failed_identification_retains_two_classes).

### Governing Obligation
Show that the quotient map from a finer to a coarser equivalence is surjective, is injective exactly when no coarse identification is lost, and composes along successive refinements.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> A theorem about supplied equivalence relations: no class is manufactured and no new primitive is inferred, and which identifications a later stage must retain is a declared task.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/Imported/GenesisDerivation/Derivation/QuotientRetention.lean::collapseMap_compose`](../../../lean4/Imported/GenesisDerivation/Derivation/QuotientRetention.lean)
- [`lean4/Imported/GenesisDerivation/Derivation/QuotientRetention.lean::collapseMap_injective_iff_reverse_refinement`](../../../lean4/Imported/GenesisDerivation/Derivation/QuotientRetention.lean)
- [`lean4/Imported/GenesisDerivation/Derivation/QuotientRetention.lean::collapseMap_surjective`](../../../lean4/Imported/GenesisDerivation/Derivation/QuotientRetention.lean)
- [`lean4/Imported/GenesisDerivation/Derivation/QuotientRetention.lean::failed_identification_retains_two_classes`](../../../lean4/Imported/GenesisDerivation/Derivation/QuotientRetention.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `missing obligation: no Rust check of quotient retention`

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0458](tfq_0458_faithful_descent_round_trip.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - [Source-edition lines 456–467](https://github.com/dbccpage/omega_codex/blob/290860dae46550b83032aef2add49f019ffae328/atlas/archive/030_genesis/paper.md#L456-L467)
  - `lean4/Imported/GenesisDerivation/Derivation/QuotientRetention.lean:27-31`
  - `atlas/archive/000_genesis/003_u1_genesis/code/fixtures/historical_claim_ledger.md:31`
