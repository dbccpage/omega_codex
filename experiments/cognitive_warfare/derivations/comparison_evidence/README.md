# Agreement and mismatch evidence

The [archived synchronous gate](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 129–131) uses a required mismatch as a witness of positive defect and treats an undefined view as unresolved. This derivation determines what follows when individual comparisons are established and other comparisons are still open.

Put an undirected edge between report slots whenever their values are known equal. Contract the connected components of this graph. The evidence is consistent over an unrestricted report alphabet exactly when every known mismatch crosses two different components. A mismatch internal to a component contradicts the equalities along a path. If each mismatch crosses components, assign a distinct value to each component to obtain a model.

For consistent evidence, a requested pair is forced equal exactly when its endpoints are in the same component. It is forced unequal exactly when a known mismatch joins the two endpoint components, in either orientation. Equality paths carry the observed mismatch to the requested slots. If the endpoints lie in distinct components without a mismatch between them, merging just those components yields a model in which the pair agrees. The distinct-label model witnesses disagreement. The status of each such pair is therefore undetermined.

The exact model criterion permits an alphabet large enough for one value per component. A fixed smaller alphabet can impose extra constraints. With a binary alphabet, for example, two inequalities \(x\ne y\) and \(y\ne z\) force \(x=z\). The Rust classification is exact for the unrestricted model.

A forced mismatch on a required identified pair gives positive endpoint defect in every completion of the observation values. An undetermined outcome means both truth values remain compatible with the supplied comparisons. A protocol that requires delivered views still checks delivery independently. A delivery receipt requires separate evidence.

The Rust classifier returns the earliest applicable observed mismatch index for each forced mismatch, or an input index for contradictory evidence. It uses connected-component labels as keys for unordered comparison pairs. The fixtures check all \(3^6=729\) input states on the six unordered pairs of four slots against all \(4^4=256\) possible labelings. They also check source indices and invalid inputs.

[Lean proof](../../../lean4/LatencyEndpoints.lean) · [Declared comparison entailment](../declared_comparison_entailment/README.md) · [Declared coverage](../declared_coverage_audit/README.md) · [Rust](../../../code/rust/src/latency_endpoints.rs) · [Rust fixtures](../../../code/rust/tests/latency_endpoints.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
