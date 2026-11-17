# First covered report change and joint stopping

The [archived asynchronous horizon](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_004952_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 123–130 and 138–148) links a local report change to a gluing refusal and bounds joint repetition by the product carrier. Both bounds use observation and transition conventions that matter for the terminal reason.

Let \(r\) be one covered report stream. An epoch starts at observation \(a\), with \(r_s=r_a\) for \(a\le s<t\) and \(r_t\ne r_a\). At destination observation \(t\), suppose a required view is defined and comes from a strictly earlier tick \(s\) in \([a,t)\). Its report is \(r_a\), so it disagrees with \(r_t\) at \(t\). An agreement gate requiring that comparison rejects the transition into \(t\). If the probe was also tested at every earlier destination in the epoch using a strictly earlier in-epoch view, \(t\) is its first mismatch. Other probes or the improvement check may stop the joint run earlier.

For an arbitrary destination \(t\), all views from \([a,t)\) mismatch exactly when \(r_t\) occurs nowhere in that interval. When the admissible staleness is \(1\le\ell\le t-a\), the eligible source is \(s=t-\ell\). This gives the same test using lag or source indices. A view from an earlier epoch, a zero-age comparison, or a missing required view needs separate evidence.

A later local return can agree with a stale view while the joint report is fresh. Consider \((0,0),(1,1),(0,1)\) in a fixed strict order with ranks \(0,1,2\). At destination \(2\), the first component uses source \(0\) and the second uses source \(1\). Both comparisons agree. The first component has returned to an earlier value even though the joint report strictly improves. This example checks the two views at destination \(2\). Continuous monitoring from the initial tick with positive in-epoch lag would have detected the earlier change at destination \(1\).

For any finite number of streams with fixed local carriers of sizes \(N_a\), put \(M=\prod_a N_a\). The \(M+1\) joint observations through tick \(M\) contain a repeated report, since there are at most \(M\) joint tuples. If every admitted step strictly improves under the same transitive irreflexive report-grounded order, a repetition contradicts an entirely admitted prefix. Thus some step fails by destination tick \(M\). When the covered change is checked as above at \(t\), the first failure is by \(\min(t,M)\). With observations numbered from one, add one to these destination tick bounds. A bound on the first failure does not fix the terminal reason when several checks can fail.

The Rust verifier finds the latest agreeing and mismatching eligible source ticks, and replays comparisons using the declared-coverage audit. The archive's two-node fixture has first mismatch at zero-based tick \(1\) with lag one. With zero lag all comparisons agree. Its first four joint reports are distinct, and the repeated fifth report gives collision at zero-based tick \(4\).

[Lean](../../../lean4/LatencyEndpoints.lean) · [Declared coverage](../declared_coverage_audit/README.md) · [Joint stopping](../joint_report_stopping/README.md) · [Rust](../../../code/rust/src/latency_endpoints.rs) · [Rust fixtures](../../../code/rust/tests/latency_endpoints.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
