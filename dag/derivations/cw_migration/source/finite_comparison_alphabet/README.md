# Comparison evidence over a finite report alphabet

The [archived reporting model](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 127–131) assigns each stream a finite local report carrier and defines its gluing defect by endpoint comparisons. Consider a set of identified observation slots sharing an alphabet of \(k\) values. Their evidence specifies some equalities and some inequalities.

Contract the connected components of the equality graph. Put a mismatch edge between component labels whenever an observed inequality joins their slots. A model over \(\{0,\ldots,k-1\}\) exists exactly when this quotient graph has a proper \(k\)-coloring. Every compatible report assignment factors through the quotient by equality propagation. A coloring pulls back to a compatible assignment. A mismatch within an equality component becomes a self-loop and rules out a coloring for every \(k\).

For a consistent instance, a required pair is forced equal exactly when adding a mismatch between the endpoints makes the quotient graph uncolorable. It is forced unequal exactly when adding equality between its endpoints and contracting the resulting components makes the graph uncolorable. If both extensions admit a model, both outcomes are compatible with the evidence. The archive's indicator defect is positive if an actual required pair mismatches. In particular, a forced mismatch makes the defect positive in every compatible assignment. For a gate that requires delivered views, delivery remains a separate condition.

The diamond example has four slots \(a,b,x,y\) and mismatch edges \(ab, ax, bx, ay, by\). With three values, \(a,b\) use different labels, and \(x,y\) must use the remaining label. With four values, \(x\) and \(y\) can instead differ. An alphabet large enough to label every equality component separately gives the [unrestricted criterion](../comparison_evidence/README.md). The [binary parity audit](../binary_comparison_parity/README.md) uses the two-label structure directly.

Rust returns one model or reports that the evidence has no model. For each required pair it tests the opposite of the base model's outcome by exact coloring search on the augmented graph. Queries are independent. Unused colors can be renamed to the first unused label, and the implementation uses this symmetry to avoid equivalent choices. The search remains exponential in the worst case. The tests compare all 729 evidence patterns on four slots with exhaustive assignments for label counts zero through four. The empty Rust instance has the empty assignment, while the Lean theorem uses slots indexed by \(\mathbb N\).

[Lean proof](../../../lean4/LatencyEndpoints.lean) · [Rust audit](../../../code/rust/src/latency_endpoints.rs) · [Rust fixtures](../../../code/rust/tests/latency_endpoints.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
