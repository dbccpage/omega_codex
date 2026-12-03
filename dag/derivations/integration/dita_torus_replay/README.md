# Six Diţă triples in dimension six

OWE-3528 asks whether any unit vector is unbiased to all three bases in one of six specified triples. DER-16572 excludes such a vector throughout the following twelve covers. The first basis is the standard basis of ℂ⁶. The second is the normalized Fourier-family matrix F₆(dx,dy), with the exponents taken modulo 24. The third is the product basis Y₂ ⊗ Qₐ. The exact cyclotomic checks verify orthonormality and pairwise unbiasedness at the six centers. [Basis entries](../../../../code/rust/src/mub/native/mub6_f6_chart.rs) · [Product bases and seed list](../../../../code/rust/src/mub/native/mub6_f6_external_b3.rs)

| Product basis | Fourier exponents (dx, dy) |
| --- | --- |
| Y₂ ⊗ Q₁ | (0, 8), (8, 0), (16, 16) |
| Y₂ ⊗ Q₂ | (0, 16), (8, 8), (16, 0) |

Each neighborhood fixes the first basis and allows every real and imaginary part of every entry of the other two matrices to vary independently by at most 1/1000 from its center. The bound therefore also holds for any choice in the box that forms an orthonormal pair of bases. The general dimension-six extension question is recorded at IMG-05.

## Native Lean proof

DER-16572 discharges OWE-3528. For any vector unbiased to the standard basis and any admissible choice of the other twelve columns, `six_seed_neighborhood_gap` produces an index j of an original column with | |⟨bⱼ,v⟩|² − 1/6 | > 1/40000. Equality at either edge of the closed band is excluded. The zero perturbation includes each center. `six_seed_no_common_vector` states the resulting nonexistence directly. [Theorems](../../../../fm/lean/math/DitaTorus.lean) · [Verification receipt](DitaTorus.json)

1. Represent each complex entry by its real and imaginary parts. Write r = 1/√6 and w = 500√3. The proof uses their nonnegative square-root equations, 6r² = 1 and w² = 750000. The seed formulas specify every entry as a scaled twelfth root of unity. Lean checks each of the six column permutations, including conjugation for the three Q₂ seeds. Conjugating both arguments preserves the squared Hermitian overlap. [Seed formulas and permutations](../../../../fm/lean/math/DitaTorus/Seeds.lean)
2. Set uₖ = 6000 conj(v₀)vₖ. Then u₀ = 1000 and each of the five remaining coordinates lies on the circle of radius 1000. Multiplying each conjugated matrix entry by 6000r turns an allowed 1/1000 coordinate error into a displacement of at most 6r < 3. Every scaled coefficient therefore fits a closed integer rectangle padded by three on each side. Dividing the resulting squared inner product by 36 × 10¹² recovers the original squared overlap. [Normalization and overlap scaling](../../../../fm/lean/math/DitaTorus.lean) · [Coefficient bounds](../../../../fm/lean/math/DitaTorus/Seeds.lean)
3. The certificate covers the product of the five complete circles. Each split includes its midpoint in both children. A trim may discard a rectangle only when its squared-radius interval excludes 1000². For a terminal box Lean computes an outward bound for the selected column and requires it to miss the entire closed target band. The same column then works for every vector in that box and every allowed perturbation. [Interval arithmetic](../../../../fm/lean/math/DitaTorus/Arithmetic.lean) · [Coverage and soundness](../../../../fm/lean/math/DitaTorus/Soundness.lean)
4. The representative cover has 121,576 binary splits and 121,577 terminal boxes. The supplied data encode a terminal column as A–L and a coordinate to split as a–e. Lean checks the products of all 57 circle rectangles and evaluates the cover in eight files using kernel reduction. `Certificate.root_covered` has no axiom dependencies. Lean reports only `propext` and `Quot.sound` for the theorem on the original matrices. [Encoding](../../../../fm/lean/math/DitaTorus/Encoding.lean) · [Circle rectangles](../../../../fm/lean/math/DitaTorus/Frames.lean) · [Complete cover](../../../../fm/lean/math/DitaTorus/Cover.lean)

From the repository root, build the proof, replay its compiled declarations through the kernel, and verify the receipt against the imported source files.

```sh
lake build DitaTorus
lake env leanchecker DitaTorus
cargo run --locked --offline --manifest-path code/rust/Cargo.toml \
  -p checks_g02 --bin check_primitive_difference -- --module DitaTorus --verify-receipt
```

Two checked controls retain the circle point (1000, 0) and distinguish a working column from a failing column on the same terminal box. Substituting the failing column in the actual cover, trimming that boundary point, and reversing the conjugation for a Q₂ entry each produced a kernel decision of false. [Controls](../../../../fm/lean/math/DitaTorus.lean)

## Independent Rust replay

Unbiasedness to the standard basis gives |vₖ|² = 1/6 for each of the six entries. Multiplication by a global phase preserves all squared overlaps, so take v₀ real and positive. Its value lies between 4082/10000 and 4083/10000, as squaring the endpoints shows. The real and imaginary parts of each of the other five entries lie between −41/100 and 41/100. These twelve closed real intervals, including the singleton Im(v₀) = 0, cover a representative of every candidate.

Six widest-coordinate bisections give 64 numbered chunks. The checker compares every chunk with the rational partition and visits both closed children of every later split. A chunk may terminate at local depth 32. The cover fails if a surviving leaf has no exclusion at that depth. All vector endpoints lie on the grid with denominator 160000. [Partition and rational reference](../../../../code/rust/src/mub/native/mub6_cover_run.rs)

### What excludes a Rust leaf

1. If the interval for (Re vₖ)² + (Im vₖ)² excludes 1/6 for any k, the whole box misses the torus.
2. Otherwise, enclose each conjugated coefficient of the last twelve basis columns in ℚ(ζ₂₄) using rational bounds for √2, √3 and √6. Round each endpoint outward to the grid with denominator 10¹². In the neighborhood run, expand both coordinate intervals by another 1/1000. Interval multiplication and addition enclose both parts of each inner product. Squaring gives a closed interval for its squared magnitude. [Cyclotomic enclosures](../../../../code/rust/src/mub/native/mub6_cyclotomic_enclosure.rs)
3. For each column j, round the distance from 1/6 to its squared-magnitude interval **down** to units of 10⁻¹². A positive distance supplies a single column j that excludes every vector and every allowed matrix tuple in that leaf. The test records the largest such bound for the leaf. The smallest of these leaf bounds gives the reported guarantee for the full torus. The column may vary from leaf to leaf.

The sum of the squared lower bounds schedules subdivision at the historical 10⁻⁹ threshold. Every acceptance also requires a positive column witness. The checker uses integer endpoint arithmetic throughout the traversal. If L = 160000 · 10¹², every real or imaginary dot-product endpoint is bounded by 12L in magnitude. The cross-multiplied squared-magnitude comparison is bounded by 1728L², which fits in signed 128-bit arithmetic. The weakest leaf in each cover is also checked with the original arbitrary-precision rational intervals and the column that excluded it. [Replay implementation](../../../../code/rust/src/mub/dita_torus_replay.rs)

### Archived cover counts and reproduction

| Scope | Chunks per seed | Certified leaves per seed | Off-torus leaves per seed | Unresolved | Maximum local depth |
| --- | ---: | ---: | ---: | ---: | ---: |
| Seed center | 64 | 1,035,821 | 858,895 | 0 | 32 |
| Closed 1/1000 neighborhood | 64 | 1,138,055 | 954,386 | 0 | 32 |

The archive supplies the historical totals for comparison. The Rust check constructs every leaf again from its seed and verifies a squared-overlap deviation of at least 1/40000 in one of the last twelve columns for every vector on the torus. The smallest certified bounds are 25,458,170 units of 10⁻¹² at each center and 31,931,570 units in each neighborhood. The two runs subdivide different sets of leaves. The archive's own minimum is expressed in the sum-of-squares residual F = (6/5) Σⱼ (|⟨cⱼ,v⟩|² − 1/6)². The replay receipt states its bound in squared-overlap units and identifies the twelve original blob hashes. [Original summaries at the pinned revision](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/e45ed2e133920aa3790af8c5e072ee9829898490/code/rust/tests/mub/artifacts) · [Earlier workspace receipt](replay.rust-workspace.json) · [Migrated replay inputs](replay.omega-mub.json)

From the repository root, run

```sh
cargo test --release --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --test dita_torus_replay -- --nocapture
```

The tests also exercise a missing, duplicate or out-of-range chunk, an incorrect product basis, a changed certified-leaf count, a zero gap and an inflated positive gap. [Integration tests](../../../../code/rust/tests/mub/test_dita_torus_replay.rs)
