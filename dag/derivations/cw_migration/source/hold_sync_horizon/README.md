# Serial hold-and-sync admission horizon

The [archived Q.4(d) argument](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 140, 146 and 208) gives a bound on authorized changes and steps to refusal. The proof below states the schedule and the indexing convention that support an elapsed-time bound.

The initial certified report is observed at tick zero. A serial attempt proposes a candidate, observes up to \(\tau\) further samples, and decides at the last sample. The candidate passes when it strictly improves on the last certified report and every sample equals the candidate. An admitted candidate becomes the next certified report. The order is fixed, transitive, irreflexive, and grounded in reports. A fixed finite carrier of size \(N\) covers the whole sequence of certified reports, including the baseline.

Let \(d_k\) be the decision tick indexed by zero-based attempt \(k\). The timing assumptions are \(d_0\le \tau+1\) and \(d_{k+1}\le d_k+\tau+1\) after every admission. Contiguous windows of one candidate and at most \(\tau\) additional samples satisfy these assumptions if an attempt starts at tick one and each admission is followed by another attempt. The Lean proof permits any admission check that implies strict grounded improvement and satisfies the decision deadlines. The hold check is one such rule.

If the first \(k\) attempts pass, the baseline and their \(k\) destinations are pairwise distinct. Thus the first refusal is on an attempt \(k<N\), after at most \(N-1\) admitted changes. Induction on the decision gaps gives
\[
d_k\le (k+1)(\tau+1)\le N(\tau+1).
\]
To attain both bounds, start at report zero, advance one rank per attempt up to \(N-1\), and propose \(N-1\) again. Use \(\tau+1\) identical samples per window, including the refused window. For \(N=1\) the first candidate already repeats the baseline.

The archived bounds \(N\) and \(N(\tau+1)+1\) are conservative in this model. The gap between the last accepted decision and refusal can occupy a whole window. Refusal on the very next tick requires a separate decision rule. Waiting before the first attempt can delay refusal arbitrarily even if later decision gaps remain exactly \(\tau+1\). The schedule assumption includes continued attempts after admission. If a supplied observation prefix ends first, the Rust replay returns no observed refusal.

The terminal can be a hold failure. For baseline \(0\), an improving candidate \(2\) and the samples \(2,1,2\) pass comparison with the baseline and agreement of the two endpoints. The middle sample violates hold stability. The Rust replay reports the improvement and stability flags separately. It also distinguishes malformed windows and reports outside the declared carrier from refusal with valid input.

[Lean proof](../../../lean4/ReportGroundedRanking.lean) · [Report-order descent](../report_order_descent/README.md) · [Endpoint comparison](../latency_endpoints/README.md) · [Rust replay](../../../code/rust/src/report_grounded_ranking.rs) · [Rust fixtures](../../../code/rust/tests/report_grounded_ranking.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
