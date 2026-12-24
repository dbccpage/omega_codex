# TFQM graph-variety import

Source revision `f80d98a507de34edfb3e77527ffd59ffc73ae73b`.
TFQM’s [graph-variety Atlas rows](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/f80d98a507de34edfb3e77527ffd59ffc73ae73b/atlas/atlas.md#L2441-L2455)
record TFQ-2640 and TFQ-2653 through TFQ-2655.

| TFQM record | Codex evidence |
| --- | --- |
| TFQ-2640 | [Imported Rust crate](../../../../code/rust/variety_fisher/lib.rs) runs separate rooted-isomorphism and automorphism searches on labelled graphs. DER-332 independently counts graphs up to relabelling. |
| TFQ-2653 | [Lean module](../../../../fm/lean/Math/Combinatorics/VarietyGraph.lean) proves the connected-graph equivalence and identifies the TFQM and DER-332 predicates for marked neighbourhood isomorphism. |
| TFQ-2654 | The Lean kernel checks the connected cases at 2, 3 and 4 vertices and a six-vertex witness with specified distinguishing radii. |
| TFQ-2655 | The Rust release test includes the seven-vertex census and matches the pinned report byte for byte. |

## Lean

DER-15100 uses a symmetric, irreflexive Boolean adjacency table on `Fin n`.
At radius `m`, each neighbourhood consists of the vertices reachable in at
most `m) steps, with its induced adjacency and its root marked.
`indiff_iff_codex` shows that the two marked-isomorphism definitions agree.
The TFQM definition gives adjacency preservation for the two inverse maps.
The DER-332 definition requires it in the forward direction. The inverse law
on the target neighbourhood lets Lean derive the reverse adjacency law.

The forward proof of the connected-graph equivalence uses automorphisms to
transport neighbourhoods. Its converse uses a radius that reaches the whole
graph from both roots. The first separating radius uses DER-332's finite
decision procedure through `indiff_iff_codex`. These changes replace the
source proof's use of `Classical.choice` while preserving its statements.

The bounded search shows every connected graph on 2, 3 or 4 vertices has a
nonidentity automorphism. It enumerates unordered edges and proves that every
simple graph occurs in the enumeration. The marked-map search fixes the root
image and filters by adjacency to it. The completeness proof justifies both
filters. These changes keep the finite decisions practical in Lean 4.33.0.

The six-vertex witness (mask 694) has edges
`02 03 05 12 14 23`. Its least distinguishing radii `K₀₂ = 2` and `K₁₃ = 1`
compare all inverse marked adjacency-preserving maps between the specified
vertex neighbourhoods, with radius as the cost. The largest of the least
radii from vertex 0 to another vertex is `R₀ = 2`. The port leaves the sharp
general radius bound and the disconnected-graph equivalence outside its scope.
The source module blob is `cdd989f3c397e5606d7279f62f49ec2b9b44d662`.
The [Lean receipt](evidence/variety_graph_verification.json) binds the adapted module
and its DER-332 dependency to their source hashes.

## Rust

The package keeps its source path because its retained tests embed the
original fixtures by relative path. The manifest uses the Codex lockfile and
existing numeric dependencies. TFQM’s governance hook, score sidecars and
least-action replay harness stay with the source repository.

| Preserved file | TFQM Git blob |
| --- | --- |
| [Library and unit tests](../../../../code/rust/variety_fisher/lib.rs) | `ca76e85a904ca8ed69d6bc6551de6d42466fa7ec` |
| [Report through six vertices](../../evidence/least_action/variety_graph_engine/n6_output.txt) | `c2f399cddb4de08e586a7f9488f105566c10bf1d` |
| [Seven-vertex report](../../evidence/least_action/variety_graph_engine/n7_output.txt) | `ab4d51fe28f4d2d5d4f088639cde47f6ac740f2a` |
| [Mutation receipt](../../evidence/least_action/variety_graph_engine/mutation_receipt.json) | `b3d1e5483039fb909df6358e89dcd0d9d47a818c` |

All 28 tests passed, including the release census and the retained 12-mutant
battery. The seven-vertex census found 1,866,256 connected graphs among
2,097,152 labelled graphs. The two searches agreed on all connected graphs
and found 725,760 labelled graphs with all pairs distinguished and trivial
automorphism group, or 144 classes up to relabelling. The exact variety
distribution and maximum were compared to the pinned fixture.

The TFQM least-action harness still refers to this crate and its fixtures.
The scoped Anomalon Rust and Lean search at
`88dccaf2ff6a4d794ad922e9be609c143b29d0d1` found no direct reference.
DER-332's Lean and Rust paths remain in use. The new Lean port explicitly
reuses its marked-neighbourhood decision procedure.

## Replay

```powershell
$env:WRITE_EVIDENCE = $null
cargo test --offline --locked --release --manifest-path code/rust/Cargo.toml -p tfqm_variety_graph -- --include-ignored
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module VarietyGraph --verify-receipt
```
