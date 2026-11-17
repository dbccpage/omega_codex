# Shared ranking across report traces

The RSI monograph's Definitions 3.1–3.3 specify a strict order grounded in a supplied report map. A positional rank can fit one trace with distinct reports. To demand the same rank across several traces, collect their required consecutive comparisons into one directed graph. [RSI monograph](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/docs/pre_integration_monograph.md), [single-trace derivation](../report_grounded_ranking/README.md)

Let \(r\to s\) mean that \(s\) occurs immediately after \(r\) in some supplied trace. A rank is a function \(\rho\) on reports satisfying \(\rho(r)<\rho(s)\) for every such edge. Along any nonempty directed walk the rank would strictly increase. A walk returning to its start therefore obstructs every shared rank.

Conversely, in an acyclic graph every directed walk has distinct vertices. If all destinations occur in a finite list, the length of every walk is bounded by the length of that list. Set \(\rho(v)\) to the maximum length of a walk ending at \(v\), with zero available from the walk consisting of \(v\) alone. Extending a maximizing walk along \(u\to v\) proves \(\rho(v)\ge \rho(u)+1\). This yields the exact criterion

\[
\exists \rho\;\forall(r\to s),\ \rho(r)<\rho(s)
\qquad\Longleftrightarrow\qquad
\text{the union of required comparisons is acyclic}.
\]

For the three traces \(01,12,20\), any two give a directed path and admit a rank. Together they require \(\rho(0)<\rho(1)<\rho(2)<\rho(0)\). Individual or pairwise compatibility thus leaves a genuine family-level obstruction.

[Lean](../../../lean4/SharedReportRanking.lean) proves both directions and checks the three-trace obstruction. [Rust](../../../code/rust/src/shared_report_ranking.rs) processes reports of zero remaining indegree and accumulates longest-path ranks. If vertices remain, following predecessors within the residual graph finds a directed cycle. The verifier checks each trace against a supplied rank, or checks each directed comparison in the supplied cycle against the input traces. [Tests](../../../code/rust/tests/shared_report_ranking.rs) compare the solver with exhaustive rank assignment for all 512 possible directed graphs on three reports, including self-loops, and exercise repeated comparisons and isolated reports.

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
