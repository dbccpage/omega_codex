# Minimum one-click defect by maximum matching

The [earlier archived proof](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_004952_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 85–91) and [later archived proof](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 91–105) use matchings to construct concrete assignments on the same 18-ray graph. The matching argument gives the exact minimum for a broader declared support.

A context chooses exactly one permitted incident ray. Each ray has two distinct endpoints. Permissions are specified for each incidence, so the same ray may be permitted at one endpoint and forbidden at the other. If any context has no permitted ray, no legal family of local selections exists. Otherwise, let \(n\) be the number of contexts, and let \(G_{\leftrightarrow}\) retain precisely the rays permitted at both their endpoints. Distinct rays may share the same pair of endpoints.

For a legal selection, let \(m\) count rays chosen at both endpoints and \(x\) count rays chosen at exactly one endpoint. Counting selected incidences gives
\[
n=2m+x.
\]
The mutually selected rays form a matching in \(G_{\leftrightarrow}\), since a context selects just one ray. Conversely, choose every ray in any matching at both of its endpoints and fill each uncovered context with any permitted choice. The resulting mutual matching contains the supplied matching. If the supplied matching is maximum, the resulting matching has the same cardinality. Hence, with \(\nu(G_{\leftrightarrow})\) the maximum matching size,
\[
\Phi_{\rm click}=n-2\nu(G_{\leftrightarrow}).
\]
The zero-defect condition on feasible supports is the existence of a perfect matching. Restricting a feasible support can only increase this minimum. A vertex cover of the mutually allowed rays bounds the matching size by the cover's cardinality, since each matching edge must meet a different cover vertex.

## Archived application

The full-support archived table has nine contexts. Each of the two archived four-ray matchings attains the maximum possible size four. Any support that keeps a size-four matching and leaves the uncovered context with a legal option still has minimum defect one. The specific last click can change.

For a stricter symmetric support, keep only rays with indices 0 through 8 in the later table's first-appearance order. The retained graph is a triangle on contexts \(B_1,B_2,B_3\), with two leaves attached to each triangle vertex. These three vertices cover every retained ray and every context has a legal option. Choosing the three matching ray IDs \(2,5,7\) gives one mutual edge from each triangle vertex to a distinct leaf. The matching size is therefore three and the exact defect is three. This is a declared combinatorial restriction of the archived support.

Lean checks local feasibility, the matching witness and its extension, the cardinality bound, the optimum, and the restricted archived example. Rust solves the finite matching problem by branching on an available context. Every matching either leaves that context unmatched or pairs it with one available neighbor. The solver memoizes the maximum over these alternatives, stops when it reaches the size bound for the remaining contexts, and reconstructs the attaining selection. The search is exact and may take exponential time and space. The fixture suite compares the result with direct enumeration of legal selections for all 4,096 incidence masks on four contexts, including 2,401 feasible masks. It also replays the full and restricted nine-context tables.

[Lean proof](../../../lean4/OneClickGluing.lean) · [Rust implementation](../../../code/rust/src/one_click_gluing.rs) · [Rust tests](../../../code/rust/tests/one_click_gluing.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test one_click_gluing
~~~
