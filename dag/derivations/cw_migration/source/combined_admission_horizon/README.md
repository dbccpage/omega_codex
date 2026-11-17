# Combined report and budget bound for admission

The archived composite theorem connects admitted improvement to purification and then to a decrease in a natural-number budget. The last inference in the archived proof tries to put a report-failure witness \(k\le N\) below \(\min(N,B_0)\) without establishing \(k\le B_0\). A separate budget witness handles that case. [Archived composite theorem](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/evidence/quantum_relational_rsi/OmegaQuantumRelationalRsi/Core.lean#L119)

Let \(s_k\) be an arbitrary trajectory, \(q(s_k)\) its report in a finite covering list of length \(N\), and \(B_k\) the remaining natural budget. Every admitted transition \(k\) must meet both conditions

\[
s_{k+1}\succ s_k,\qquad B_{k+1}<B_k .
\]

The order is fixed, irreflexive, transitive, and grounded in \(q\). Admission can also require other conditions. Grounding and the carrier argument give a failed strict comparison at a source tick \(k<N\), so that transition cannot be admitted. Independently, after \(n\) consecutive admissions from tick zero, induction gives \(n+B_n\le B_0\), since each strict decrease is at least one. Thus some transition at a source tick \(k\le B_0\) fails admission. Take the witness for the smaller of the two bounds. [Report horizon](../report_order_descent/README.md), [prefix spending](../finite_prefix_budget/README.md)

The first non-admitted transition has source index at most \(\min(N-1,B_0)\). Its destination observation has index at most \(\min(N-1,B_0)+1\). The bound applies to the admitted prefix of the declared comparison. Later events and physical stopping depend on the trajectory and its rule. A budget paid only by some improving transitions gives no corresponding bound on the count of all improving transitions.

For any \(N>0\) and \(B_0\), put \(m=\min(N-1,B_0)\) and use report, state, and order on the natural chain \(0,\ldots,N-1\). Let \(s_k=\min(k,m)\) and \(B_k=B_0-s_k\). Both conditions hold exactly at source ticks \(k<m\), so the first non-admission occurs at \(m\). This proves sharpness for the stated assumptions.

[Lean](../../../lean4/ReportGroundedRanking.lean) proves the prefix inequality, budget failure, combined bound, and attaining trace. [Rust](../../../code/rust/src/report_grounded_ranking.rs) scans a finite prefix using the validated report order and strict budget decrease as its two admission tests. It returns the first source tick and which condition failed. The [tests](../../../code/rust/tests/report_grounded_ranking.rs) replay 72 instances of attainment and check each independent failure reason and an unknown report.

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
