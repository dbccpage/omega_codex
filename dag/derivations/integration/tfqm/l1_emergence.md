# Stage 07 · L1 emergence

TFQM records two distinct routes to a weighted L1 expression. The edgewise route supplies observer hypotheses H1 through H5. The signed-permutation example uses two integer coordinates and natural weights. The replica example compares the scaling of two aggregates. The full gauge classification, the passage from residuals to sector weights, and the infinite-dimensional quotient remain open in the source.

The [Stage 07 crosswalk](l1_emergence.json) carries 12 registry rows, nine nodes, 26 routes and 27 referenced nodes outside this stage. It preserves the original statements, terms recorded in those statements, route directions, status labels and UUIDs. The source is [TFQM at be848a5](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/be848a5c3858ec1babe9201464bfc3cb66a2413a).

## Reading the records

All 12 record pages already existed in Omega. Before the citation updates, eleven matched the source blobs exactly. TFQ-0005 differed only in line endings. Stage 07 originally used directory links for individual declarations. The updated links lead to the corresponding module here or at the pinned source. Digest-only citations with no located declaration retain their original text.

TFQ-0353 and TFQ-0357 have the same UUIDs across the TFQM registry, record pages and existing Omega nodes. Their TFQM page headers say `SOURCE_RECORD` and the source registry says `PROVED_LEAN`. Omega catalogs both under Stage 06 WDP. Its TFQ-0357 links the weighted characterization to DER-11040, with unit-vector normalization needed for unweighted L1. The crosswalk preserves each reading and gives the existing Omega proof and receipt paths.

## Proofs and their terms

- For integer coordinates, the eight signed permutations preserve the sum of absolute values and send (1, 2) to eight distinct images. For natural weights, coordinate-swap invariance of the weighted sum is equivalent to equality of the two weights. The bundled theorem reports `propext` and `Quot.sound`. [Gauge proof](../../../../fm/lean/Math/Analysis/L1SignedPermutationGauge.lean)
- For natural numbers c, a and b, scaling both coordinates by c multiplies their sum by c and their sum of squares by c². The source receipt reports no axioms for `scaleSum` and `propext` for `scaleSquares`. At (3, 4), doubling gives a coordinate sum of 14 and a sum of squares of 100. [Replica proof](../../../../fm/lean/Math/Analysis/L1ReplicaScale.lean)
- The coordinate representation theorems recover a weighted sum under their coordinate axioms. The orbit results identify weights under the stated symmetry and collapse them under uniformity. The archived receipt lists axiom dependencies per declaration. [Coordinate proof](../../../../fm/lean/Math/Imported/CoordinateWiseAdditivity/Gs003CoordinateL1.lean)
- For integer lists of matching lengths, a dual vector within capacity that annihilates every coboundary and closes the primal–dual gap bounds the objective at every comparison potential. The source receipt reports `Classical.choice`, `Quot.sound` and `propext` for `general_finite_certificate_optimality`. [Certificate proof](../../../../fm/lean/Math/Imported/L1ObstructionFramework/LpGeneralCertificate.lean)

Seven directly used proof files and three local imports are bound to the pinned blobs, together with their source contracts. The two historical WDP paths are mapped to the pinned imported modules by namespace and declaration. The [standalone Lake project](../../../../lean4/TfqmL1Emergence/lakefile.toml) uses TFQM's Lean 4.35.0 and Mathlib lock. Three retained receipts match four source files by SHA-256 and record 149 declaration entries. These are historical results. This migration ran zero Lean builds.

## Finite checks

Run the dependency-free Rust replay from the repository root.

```text
cargo test --offline --locked --jobs 1 --manifest-path code/rust/tests/tfqm_l1_emergence/Cargo.toml
```

The five tests cover the eight signed permutations, both coordinate windows, the integer scaling range, weight comparisons on the axes, the equal-squared-length example and the six replica triples. The two pinned reference programs ran separately and passed 3,181 and 22 conditions. Six WDP Rust modules cited by the registry are already byte-identical in Omega's TFQM import. Their destinations are listed in the crosswalk.
