# [TFQ-0523] sn-e12-circulation-functional

> **Stage**: `MSSN_SN` | **Status**: `SOURCE_RECORD`  
> **UUID**: `e7d71799-b168-52a6-a3e9-d8865af6de80`  
> **Parent Derivation**: [TFQ-0522](tfq_0522_sn_e08_weighted_l1_duality.md)

> The status above is TFQM’s source classification. [Omega migration record](../integration/tfqm/stage_05_records.md)

---

## 1. Abstract & Formal Statement

[Eschaton claim E-07](../../../atlas/archive/000_eschaton/paper_claim_ledger.md#e-07).

Example E12 takes the oriented triangle a→b→c→a with C₀ = C₁ = ℤ³, coboundary d₀ and supplied edge record x = (1,0,0). On the open path a→b→c the potential g = (0,1,1) realizes the first two records but predicts −1 on ca. The circulation I(x) = x_ab + x_bc + x_ca vanishes on every d₀g and I(x) = 1, so no integer or rational potential realizes all three records; conversely I(x) = 0 gives the potential (0, x_ab, x_ab + x_bc), so im d₀ = ker I and C¹/im d₀ ≅ ℤ. The combined paper states the same criterion over ℤ, and Cochain.lean establishes it as triangle_repair_invariant and triangle_repair_exact_iff.

### Governing Obligation
Check I∘d₀ = 0, replay the local potential g = (0,1,1), establish both inclusions of im d₀ = ker I, and return I(x) = 1 as the obstruction certificate for x = (1,0,0).

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `Declared oriented incidence of the triangle graph adapter, not the intrinsic meaning of <ab> (assumption)`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> Lean covers the criterion over ℤ; the rational case is the same written argument. With edge evidence fixed the result is a certificate, not a repair, changing one entry is a separately priced response, and the example is not a Genesis stage.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/Imported/PreGenesisToMssn/Cochain.lean::triangle_repair_exact_iff`](../../../atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Cochain.lean)
- [`lean4/Imported/PreGenesisToMssn/Cochain.lean::triangle_repair_invariant`](../../../atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Cochain.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `missing obligation: no Rust check of the converse potential (0, x_ab, x_ab + x_bc); the MSS-N circulation audit is recorded under TFQ-0534`

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0525](tfq_0525_sn_e19_torsion_erased_over_q.md)
- [TFQ-0526](tfq_0526_sn_e20_observer_completion.md)
- [TFQ-0527](tfq_0527_sn_e21_repair_rank.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - [Source-edition lines 797–803](https://github.com/dbccpage/omega_codex/blob/290860dae46550b83032aef2add49f019ffae328/atlas/archive/010_pregenesis_to_minimal_symbol_systems/paper.md#L797-L803)
  - `external:sha256:7756423a02888ae5532df2549868d088c1e68fb2bffc6a5de003d1c89fd93802:48-51`
  - `external:sha256:7756423a02888ae5532df2549868d088c1e68fb2bffc6a5de003d1c89fd93802:52-54`
