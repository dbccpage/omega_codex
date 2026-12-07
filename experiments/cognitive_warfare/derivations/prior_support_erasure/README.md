# Fixed-prior recovery for uniform supports under complete erasure

Each fine row is uniform on a \(k\)-point support \(S_t\) of an \(n\)-point alphabet with \(1\le k\le n\). A constant report leaves one recovery law \(q\) for every parameter. Let \(w_t\ge0\) be prior weights of total \(W>0\), and define the inclusion weights \(c_x=\sum_{t:x\in S_t}w_t\). The [cap-and-refill reduction](../uniform_support_erasure/README.md) improves the overlap with each row and therefore also improves the prior-weighted overlap. It suffices to take \(0\le q_x\le1/k\).

For capped \(q\), write \(u_x=kq_x\). The weighted error is

\[
\sum_t \frac{w_t}{W}\operatorname{TV}(q,p_t)
=1-\frac{1}{kW}\sum_x c_xu_x,\qquad 0\le u_x\le1,\quad \sum_xu_x=k.
\]

Take a set \(U\) of \(k\) coordinates with largest inclusion weights. Choose a threshold \(\tau\) equal to the smallest weight on \(U\). The mass missing on \(U\) equals the mass allocated outside it. Therefore

\[
\sum_{x\in U} c_x(1-u_x)
\ \ge\ \tau\sum_{x\in U}(1-u_x)
\ =\ \tau\sum_{x\notin U}u_x
\ \ge\ \sum_{x\notin U}c_xu_x .
\]

This proves that the uniform law on \(U\) attains the smallest fixed-prior error

\[
\delta_{w/W}=1-\frac{\sum_{x\in U}c_x}{kW}.
\]

The cutoff allows ties and zero prior weights. When \(k=n\) the error is zero. When all inclusion weights are equal, the formula agrees with the [balanced erasure value](../balanced_erasure_recovery/README.md).

For the supports \(\{0,1\},\{0,2\},\{0,3\}\) and equal prior weights, the selected law can be uniform on \(\{0,1\}\). Its row errors are \(0,1/2,1/2\), which average to the optimum \(1/3\). The [uniform recovery problem](../uniform_support_erasure/README.md) also has value \(1/3\) here, attained by a law that instead equalizes the row errors.

[Lean](../../../lean4/BoundedLoss.lean) checks the exchange of the two finite sums, the threshold bound for a supplied partition, and attainment by filling the selected coordinates. The proof uses common integer units. The prior normalization and cap-and-refill argument above give the statement for real laws and priors.

[Rust](../../../code/rust/src/deficiency_lp/support_erasure.rs) computes inclusion weights and sorts coordinates by decreasing weight, resolving ties by smaller index. It returns the exact rational error and a stochastic kernel. The [tests](../../../code/rust/tests/task_compression.rs) compare it with independently enumerated subsets and the full weighted LP for 26 priors on the overlapping supports, replay the returned kernel, and cover ties, large weights, and invalid inputs.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test task_compression`.
