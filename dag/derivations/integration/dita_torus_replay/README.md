# Six Diţă triples in dimension six

OWE-3528 asks whether any unit vector is unbiased to all three bases in one of six specified triples. DER-16572 excludes such a vector throughout the following twelve covers. The first basis is the standard basis of ℂ⁶. The second is the normalized Fourier-family matrix F₆(dx,dy), with the exponents taken modulo 24. The third is the product basis Y₂ ⊗ Qₐ. The exact cyclotomic checks verify orthonormality and pairwise unbiasedness at the six centers. [Basis entries](../../../../code/rust/src/tfqm_import/mub/native/mub6_f6_chart.rs) · [Product bases and seed list](../../../../code/rust/src/tfqm_import/mub/native/mub6_f6_external_b3.rs)

| Product basis | Fourier exponents (dx, dy) |
| --- | --- |
| Y₂ ⊗ Q₁ | (0, 8), (8, 0), (16, 16) |
| Y₂ ⊗ Q₂ | (0, 16), (8, 8), (16, 0) |

Each neighborhood fixes the first basis and allows every real and imaginary part of every entry of the other two matrices to vary independently by at most 1/1000 from its center. The bound therefore also holds for any choice in the box that forms an orthonormal pair of bases. The general dimension-six extension question is recorded at IMG-05.

The DAG registers the exact Rust result under DER-16572. Its discharge rule requires a verified native Lean theorem, so OWE-3528 stays open with the Rust replay as a ready input. The imported Lean pilot for the (0, 16) seed proves positivity on a union of 1,024 boxes given a per-box hypothesis called `bound_certified`. The remaining native step is to derive each exclusion from its matrix entries and prove that the boxes cover the full gauge domain across all twelve cases. [Lean pilot](../../../../lean4/tfqm/KernelReflection1024.lean#L1192)

## Why the search covers every candidate

Unbiasedness to the standard basis gives |vₖ|² = 1/6 for each of the six entries. Multiplication by a global phase preserves all squared overlaps, so take v₀ real and positive. Its value lies between 4082/10000 and 4083/10000, as squaring the endpoints shows. The real and imaginary parts of each of the other five entries lie between −41/100 and 41/100. These twelve closed real intervals, including the singleton Im(v₀) = 0, cover a representative of every candidate.

Six widest-coordinate bisections give 64 numbered chunks. The checker compares every chunk with the rational partition and visits both closed children of every later split. A chunk may terminate at local depth 32. The cover fails if a surviving leaf has no exclusion at that depth. All vector endpoints lie on the grid with denominator 160000. [Partition and rational reference](../../../../code/rust/src/tfqm_import/mub/native/mub6_cover_run.rs)

## What excludes a leaf

1. If the interval for (Re vₖ)² + (Im vₖ)² excludes 1/6 for any k, the whole box misses the torus.
2. Otherwise, enclose each conjugated coefficient of the last twelve basis columns in ℚ(ζ₂₄) using rational bounds for √2, √3 and √6. Round each endpoint outward to the grid with denominator 10¹². In the neighborhood run, expand both coordinate intervals by another 1/1000. Interval multiplication and addition enclose both parts of each inner product. Squaring gives a closed interval for its squared magnitude. [Cyclotomic enclosures](../../../../code/rust/src/tfqm_import/mub/native/mub6_cyclotomic_enclosure.rs)
3. For each column j, round the distance from 1/6 to its squared-magnitude interval **down** to units of 10⁻¹². A positive distance supplies a single column j that excludes every vector and every allowed matrix tuple in that leaf. The test records the largest such bound for the leaf. The smallest of these leaf bounds gives the reported guarantee for the full torus. The column may vary from leaf to leaf.

The sum of the squared lower bounds schedules subdivision at the historical 10⁻⁹ threshold. Every acceptance also requires a positive column witness. The checker uses integer endpoint arithmetic throughout the traversal. If L = 160000 · 10¹², every real or imaginary dot-product endpoint is bounded by 12L in magnitude. The cross-multiplied squared-magnitude comparison is bounded by 1728L², which fits in signed 128-bit arithmetic. The weakest leaf in each cover is also checked with the original arbitrary-precision rational intervals and the column that excluded it. [Replay implementation](../../../../code/rust/src/tfqm_import/mub/dita_torus_replay.rs)

## Results and reproduction

| Scope | Chunks per seed | Certified leaves per seed | Off-torus leaves per seed | Unresolved | Maximum local depth |
| --- | ---: | ---: | ---: | ---: | ---: |
| Seed center | 64 | 1,035,821 | 858,895 | 0 | 32 |
| Closed 1/1000 neighborhood | 64 | 1,138,055 | 954,386 | 0 | 32 |

The archive supplies the historical totals for comparison. The Rust check constructs every leaf again from its seed and verifies a squared-overlap deviation of at least 1/40000 in one of the last twelve columns for every vector on the torus. The smallest certified bounds are 25,458,170 units of 10⁻¹² at each center and 31,931,570 units in each neighborhood. The two runs subdivide different sets of leaves. The archive's own minimum is expressed in the sum-of-squares residual F = (6/5) Σⱼ (|⟨cⱼ,v⟩|² − 1/6)². The replay receipt states its bound in squared-overlap units and identifies the twelve original blob hashes. [Original summaries at the pinned revision](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/e45ed2e133920aa3790af8c5e072ee9829898490/code/rust/tests/mub/artifacts) · [Source-bound receipt](replay.rust-workspace.json)

From the repository root, run

```sh
cargo test --release --locked --offline --manifest-path code/rust/Cargo.toml \
  -p theory_of_finite_qm --test dita_torus_replay -- --nocapture
```

The tests also exercise a missing, duplicate or out-of-range chunk, an incorrect product basis, a changed certified-leaf count, a zero gap and an inflated positive gap. [Integration tests](../../../../code/rust/tests/mub/test_dita_torus_replay.rs)
