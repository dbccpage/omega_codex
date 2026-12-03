# [TFQ-0515] sn-endpoint-lemma

> **Stage**: `MSSN_SN` | **Status**: `PROVED_LEAN`  
> **UUID**: `73f17d1a-9cbe-5e41-aeb2-52d91dcce353`  
> **Parent Derivation**: [TFQ-0514](tfq_0514_sn3_cost_two_unary_mark.md)

> The status above is TFQM’s source classification. [Omega migration record](../integration/tfqm/stage_05_records.md)

---

## 1. Abstract & Formal Statement

[Eschaton claim WDP-P000-010](../../../atlas/archive/000_genesis/paper/paper_claim_ledger.md#wdp-p000-010).

For a supplied irreflexive relation R, R(a,b) implies a ≠ b, since a = b would turn the witness into R(a,a); so the support of an asserted pair has exactly two elements, |{a,b}| = 2. This counts endpoints, not witnesses: single_oriented_witness_consistent builds a model with one forward witness and no reverse witness, so endpoints are 2 while witnesses can be 1. For the pointed two-element directed graph D₂ = ({0,1}, 0→1), each asserted pair (a,b) receives exactly one point-preserving map with f(0) = a and f(1) = b, and that map preserves the edge (D2_initial_pointed).

### Governing Obligation
From irreflexivity and R(a,b) derive a ≠ b, report endpoint count 2 separately from witness multiplicity, and give the unique point-preserving map from D₂ to each asserted pair.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `Irreflexivity and orientation of R as declared inputs, not consequences of <> (assumption)`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> D₂ is initial only among pointed structures with an asserted pair; the combined paper says this does not make D₂ initial in an unspecified category of all systems. The sn-wire grammar accepts <a->a>, so irreflexivity is checked by verify_wir and not by parsing.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/Imported/GenesisDerivation/Derivation/PrimDiff.lean::D2_initial_pointed`](../../../atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation/PrimDiff.lean)
- [`lean4/Imported/GenesisDerivation/Derivation/PrimDiff.lean::irrefl_witness_ne`](../../../atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation/PrimDiff.lean)
- [`lean4/Imported/GenesisDerivation/Derivation/PrimDiff.lean::single_oriented_witness_consistent`](../../../atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation/PrimDiff.lean)
- [`lean4/Imported/SymmetricGroupPresentations/SnTheorems.lean::irrefl_witness_distinct`](../../../atlas/archive/000_genesis/001_pregenesis_mssn/lean4/SnTheorems.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `missing obligation: no Rust check of the endpoint lemma in the S(n) strand`

---

## 4. Downstream Derivations (Outgoing DAG Links)

*None (Leaf or Terminal derivation in current tree)*

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - [Source-edition lines 302–307](https://github.com/dbccpage/omega_codex/blob/290860dae46550b83032aef2add49f019ffae328/atlas/archive/010_pregenesis_to_minimal_symbol_systems/paper.md#L302-L307)
  - `external:sha256:7cd90f66662c2628f0fcc5d8fb3154cfa6b0c4274de439fb73be21b2eb5673f7:58-66`
  - `external:sha256:17ebebc4a063d888d237da44f44f0937e15f6920e8e6fc63fbdf83909718616c:32-35`
