# Binary graph boundaries and the exact one-click condition

The [earlier draft](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_004952_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 58 and 91) describes the parity map from rays to contexts and its transpose. The [later draft](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 63, 89, and 104) describes the same map as the boundary of the context graph and calculates the all-ones obstruction. Each ray contributes one edge between its two contexts. The earlier and later drafts number the bases differently. [Incidence and one-click derivation](../archived_ray_parity/README.md).

## Boundary image and quotient

Let \(G=(V,E)\) be a finite undirected graph and work over \(\mathbb F_2\). Write \(\mathbf e_v\) for the point vector at \(v\) and define \(\partial(uv)=\mathbf e_u+\mathbf e_v\). Chain coefficients are binary. Lean represents a chain by a list of edge occurrences, so repeated occurrences cancel in pairs. A loop adds its endpoint twice. The boundary of a walk is the sum of its endpoint vectors.

Choose one root per connected component and a walk \(P_v\) from the root of \(v\)'s component to \(v\). For a binary vertex chain \(t\), let \(S(t)\) put the parity of the chain's mass in each component at its root. Every edge has zero component parity. Conversely, summing the walks \(P_v\) for which \(t(v)=1\) gives an edge chain \(A\) with
\[
\partial A = t + S(t).
\]
Hence \(t\) is a boundary exactly when every component has even target mass. Two chains give the same class in \(C_0/\operatorname{im}\partial=H_0(G;\mathbb F_2)\) exactly when they have the same component parities. Every root-supported binary assignment represents its own syndrome, so the quotient has one bit per component.

For the binary dot product \(\langle f,g\rangle=\sum_v f(v)g(v)\), the transpose sends a vertex probe to the XOR of its values at the endpoints of each edge. Its kernel consists of the probes constant on each component. The component indicators belong to this kernel, and a target is orthogonal to every kernel probe precisely when it has zero syndrome. This checks the archive's image–kernel identity for the declared incidence map.

## Nearest boundary and archived obstruction

Any boundary differs from an odd target on at least one vertex in each component with odd target mass. The walk construction differs precisely at those roots. Thus the minimum Hamming distance to the boundary image is the number of odd components. Rust constructs the same residual using a breadth-first spanning forest. In reverse discovery order it selects a vertex's parent edge when the accumulated parity below that vertex is odd. This leaves at most one residual at each root and takes linear time in vertices and edges.

For the archived graph, \(B_1\) reaches \(B_2,B_3,B_4,B_5\) directly, \(B_2\) leads to \(B_6,B_7\), and \(B_3\) leads to \(B_8,B_9\). Lean checks those walks against the 18 edges. Consequently the quotient has one bit and the nine-entry all-ones chain represents its nonzero class. The minimum vertex Hamming distance of this chain to the graph-boundary image is one.

The exact one-click equation counts marked rays as integers and requires exactly one at each context. Reducing it modulo two gives the graph-boundary equation with target \(\mathbf 1\). Its failure suffices to refute exact gluing. Its solvability can leave an exact-one obstruction. On the four-vertex star, selecting all three edges has the all-ones binary boundary. Every leaf forces its edge to be marked in a proposed common one-click assignment, and the center would then have three marked rays. In the local one-click problem on that star, the center can agree with just one of the three leaves, so the edge-mismatch minimum is two. The vertex repair and edge-mismatch minima happen to coincide on the nine-context table. The separate matching witnesses establish the edge-mismatch upper bound there.

Lean checks 18 results. Rust tests compare 33,867 graph and target pairs with exhaustive edge-subset minima and independently enumerate null probes. They also check all 512 targets on the archived graph, the star, isolated vertices, parallel edges, and loops.

[Lean proof](../../../lean4/ContextGraphBoundary.lean) · [Rust implementation](../../../code/rust/src/context_graph_boundary.rs) · [Rust tests](../../../code/rust/tests/context_graph_boundary.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test context_graph_boundary
~~~
