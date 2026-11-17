# Report order descent and first failed comparison

The archival quantum relational RSI argument uses order descent to derive a finite horizon for strict improvement. Its order assumptions and indexing can be checked for an arbitrary state type, including a supplied density-matrix type. [RSI monograph](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/docs/pre_integration_monograph.md), [archived core](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/evidence/quantum_relational_rsi/OmegaQuantumRelationalRsi/Core.lean)

Let \(q:S\to R\) be the report map and \(D(x,y)\) a comparison of states. Grounding requires that a true comparison survive replacement of both states by states with equal respective reports. Define

\[
D_R(a,b)\iff \exists x,y,\ q(x)=a\ \wedge\ q(y)=b\ \wedge\ D(x,y).
\]

Grounding gives \(D_R(q(x),q(y))\iff D(x,y)\). Conversely, this equality for any factor implies grounding. All exact factors agree on occupied report pairs. The given existential factor is false on pairs involving an unoccupied report. If \(D\) is irreflexive, a putative comparison from a report to itself would transfer to a state compared to itself. If \(D\) is transitive, align the two witnesses for the shared middle report and compose the state comparisons. Thus \(D_R\) is a strict order.

Suppose a fixed strict grounded order evaluates a trajectory whose reports lie in a covering list of length \(N\). If the first \(N\) comparisons were improvements, the prefix of \(N+1\) observations would have distinct reports by the single-trace result. That exceeds the list length, so some comparison \(D(s_{k+1},s_k)\) fails at source tick \(k<N\), with destination tick \(k+1\le N\). This sharpens the archived loose source-index bound \(k\le N\). The underlying state trajectory can continue beyond the failed comparison. [Single-trace result](../report_grounded_ranking/README.md)

The first repeat can itself be reached by an improving step. In \(A,B,A\) with \(A\) strictly above \(B\), \(A\to B\) fails and \(B\to A\) improves. The counting proof therefore locates a failure somewhere in the prefix leading to the repeat. [Archived correction](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/REVIEW_CORRECTIONS_2026_10_24.md)

[Lean](../../../lean4/ReportGroundedRanking.lean) checks descent, uniqueness on occupied pairs, strictness preservation, the finite horizon, and the corrected example. [Rust](../../../code/rust/src/report_grounded_ranking.rs) verifies a supplied finite state comparison table against one representative per report, checks irreflexivity and transitivity on the quotient, and then reports the first failed comparison on a supplied report trace. It reports an unknown value if it encounters one before the result can be determined. The [tests](../../../code/rust/tests/report_grounded_ranking.rs) compare extraction with direct grounding and strictness checks for all 512 Boolean tables on a three-state fixture and replay the repeat example.

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
