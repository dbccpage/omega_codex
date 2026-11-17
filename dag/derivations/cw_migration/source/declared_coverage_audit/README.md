# Declared coverage under live rewiring

The [archived coverage model](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_004952_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 108–112, 128 and 134) distinguishes required undirected edges from the subset that is live at a tick. Expand each undirected edge into its two directed checks. Write \(P\) for all required probes and \(L\subseteq P\) for the live subset. A probe compares the sender's held view at the receiver to the sender's report at the evaluation tick.

For defined views, write \(b_p=1\) when the endpoints differ and \(b_p=0\) when they agree. The declared mismatch count satisfies
\[
D_P=\sum_{p\in P} b_p
    =\sum_{p\in L} b_p+\sum_{p\in P\setminus L} b_p.
\]
With the view values held fixed, changing which probes are live can change \(D_L\) while \(D_P\) stays fixed. In particular a nonempty live subset can show zero mismatches while an omitted required probe disagrees.

Among arbitrary assignments of mismatch flags, a zero count on \(L\) implies a zero count on \(P\) exactly when every required probe belongs to \(L\). If one required probe is omitted, assign the only mismatch to that probe. The universal statement concerns the probe list and flags alone. For a particular trace, held or independently supplied views can establish agreement on omitted probes.

A required probe with no delivered view is unresolved. Certification requires every probe to have a view and every view to agree. Thus certifying the declared list is equivalent to certifying both the live and omitted sublists. An omitted probe with a held view can still contribute a definite mismatch. The audit retains both mismatch witnesses and missing view indices.

Increasing a view's age can also change its value. For the trace \(0,1,0\) at tick \(2\), a view from tick \(1\) disagrees, while a held view from tick \(0\) agrees. This gives a counterexample to the archival claim that greater effective latency never restores gluing. Here the comparison reads endpoints, so the intermediate change persists in the history even when the final check agrees.

Rust accepts one record per required directed probe with its live flag and the source tick of its last delivered view. It derives the live result by filtering the same evidence used for the declared result. The fixtures cover every three-probe combination of live status and view status, an omitted held view, a missing view, and an invalid future source.

[Lean proof](../../../lean4/LatencyEndpoints.lean) · [Endpoint criterion](../latency_endpoints/README.md) · [Rust audit](../../../code/rust/src/latency_endpoints.rs) · [Rust fixtures](../../../code/rust/tests/latency_endpoints.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
