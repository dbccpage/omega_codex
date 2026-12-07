# Exact recovery error for balanced supports under complete erasure

Let the fine alphabet \(X\) have \(n>0\) points. Each parameter \(t\) has the uniform law \(p_t\) on a support \(S_t\subseteq X\) of the same size \(k>0\). A constant report erases the fine observation. Assume there are nonnegative weights \(w_t\) with sum \(W>0\) for which the inclusion weight \(\sum_{t:x\in S_t}w_t\) has a common value \(C\) for all \(x\in X\). Counting the weighted incidences by rows and by columns gives \(kW=nC\).

A recovery from the sole report is a law \(q\) on \(X\). For any parameter \(t\), its variation error is at least \(q(X\setminus S_t)\), since the target gives that event probability zero. Average over the prior \(w/W\):

\[
\sum_t\frac{w_t}{W}\operatorname{TV}(q,p_t)
\ \ge\ \sum_{x\in X} q(x)\left(1-\frac C W\right)
\ =\ 1-\frac{k}{n}.
\]

The worst-row error is at least the weighted mean. For the uniform law \(q(x)=1/n\), the signed residual on each support point is \(1/n-1/k\le 0\), while the residual off the support is \(1/n\). Its positive mass is exactly \(1-k/n\) for every row. Both the prior-weighted and uniform report-to-fine deficiencies therefore equal \(1-k/n\), and this balancing prior is least favorable.

The same incidence condition gives an attaining bounded decision problem. Action \(x\) pays one exactly when \(x\in S_t\). The fine classifier chooses its observed point and scores one. Every action on the sole report scores \(k/n\) under the balancing prior, so the fine advantage is exactly \(1-k/n\).

The complete family of all \(k\)-subsets is balanced under the uniform prior. More generally, the condition is weighted and permits repeated supports or a zero weight on some parameters. The three two-point supports of a triangle give \(1/3\). Singleton supports with each point represented and equal inclusion weight give \(1-1/n\). When \(k=n\), recovery is exact.

[Lean](../../../lean4/BoundedLoss.lean) checks the omission-event inequality, weighted incidence count, weighted bound, cross-multiplied optimal lower bound, and the coordinate and total uniform error formulas. Integers represent a common error scale. The normalized proof above applies to real laws and weights.

[Rust](../../../code/rust/src/deficiency_lp/compression.rs) checks whether a supplied experiment and prior satisfy the hypotheses, then returns the uniform kernel and exact rational error. An unsupported family yields an empty result. The routine checks the supplied prior and does not search for one. [Tests](../../../code/rust/tests/task_compression.rs) compare both LP optima on the ten complete subset families with \(1\le k\le n\le4\), replay every returned kernel on the original rows, and exercise unequal and sparse balancing weights and failed hypotheses.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test task_compression`.
