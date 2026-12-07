# Entailment of declared comparisons

The [archived coverage model](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_004952_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 108–113 and 134) distinguishes declared checks from live links. The [common-source argument](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (line 145) gives a sufficient way to force equality of two joint reports. The result here characterizes when equality evidence can entail a declared comparison.

An observation slot names a fixed report value, such as stream \(a\) at tick \(s\). Verified equalities between slots form the edges of an undirected graph \(G\). A declared comparison \((x,y)\) follows for every assignment consistent with those equalities exactly when \(x\) and \(y\) are in the same component of \(G\). For a set of required comparisons, apply this criterion to each pair. Adding only entailed pairs leaves the connected components unchanged.

For sufficiency, equality propagates along a path. For necessity, a binary assignment can be constant on each component and different across the endpoints of any disconnected pair. Lean also proves that assigning the component itself as a label separates all disconnected pairs simultaneously. Rust labels each slot by the least index in its component and returns the indices of the unforced required pairs. This label vector satisfies the established equalities and witnesses every listed failure of entailment.

For joint reports at ticks \(s\) and \(t\), equality follows for all assignments exactly when each stream separately connects \(s\) and \(t\). A comparison from \(s\) to \(t\) in every stream is sufficient. Different streams can use different paths. For instance, one stream can connect \(0\) directly to \(3\), while another connects \(0\) to \(1\) and \(1\) to \(3\). A fresh joint report at \(t\) requires some tested disagreement if those paths exist. A link or observation in one stream imposes no equality on a different stream unless independent evidence supplies such an equality.

The declared protocol may additionally require a delivered view. If all declared endpoint equalities follow from established comparisons, certification under that protocol is equivalent to delivery for every required check. A path proves equality of identified slots. Delivery and source-tick identity require separate evidence.

The Rust API accepts fixed slot identifiers and established comparisons. Callers use distinct slots for different streams and for different reports, and supply evidence that the established comparisons agreed. The fixtures check all four-slot undirected graphs against every binary assignment, a joint equality reached by different paths, invalid endpoints, and a case where equality is entailed while delivery remains unresolved.

[Lean proof](../../../lean4/LatencyEndpoints.lean) · [Pairwise comparison coverage](../latency_comparison_coverage/README.md) · [Declared coverage audit](../declared_coverage_audit/README.md) · [Rust](../../../code/rust/src/latency_endpoints.rs) · [Rust fixtures](../../../code/rust/tests/latency_endpoints.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
