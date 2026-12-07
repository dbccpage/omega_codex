# An upper bound from conditional recovery

Let \(F_y\) be a fiber of a deterministic report, \(p_\theta\) the fine experiment row of mass \(M>0\), and \(q_\theta(y)=\sum_{x\in F_y}p_\theta(x)\). For each report with positive mass under some parameter, choose one reference \(r_y\) with \(q_{r_y}(y)>0\) and put

\[
k_y(x)=\frac{p_{r_y}(x)}{q_{r_y}(y)} \quad (x\in F_y).
\]

This recovery row is zero outside the fiber. Reports that are absent under every parameter receive any point mass within the fiber. For \(x\in F_y\), the residual of the recovered row is

\[
p_\theta(x)-(q_\theta K)(x)=
\frac{p_\theta(x)q_{r_y}(y)-q_\theta(y)p_{r_y}(x)}{q_{r_y}(y)}.
\]

Each residual fiber has sum zero because this kernel returns all its report mass to that fiber. Hence the normalized variation for parameter \(\theta\) is

\[
\frac{1}{M}\sum_{y:q_\theta(y)>0}q_\theta(y)\,
 \operatorname{TV}\!\left(p_\theta(\cdot\mid y),p_{r_y}(\cdot\mid y)\right).
\]

Taking the maximum over the supplied parameters gives the exact worst-case error of this kernel and therefore an upper bound on uniform reverse deficiency. This upper bound is zero exactly when the [conditional laws agree](../report_sufficiency/README.md). A failed conditional comparison supplies a [lower bound](../report_recovery_lower_bound/README.md), and the two quantities then bracket the optimum. The choice of reference can affect the recovery. For two merged point masses, the first reference has error one while the minimax recovery has error one half.

[Lean](../../../lean4/BoundedLoss.lean) checks the scaling of the cross-product residual, addition of the fiber allowances, the equality of positive and negative residual mass under balance, and the equivalence between a uniform bound and a bound on the finite maximum. The displayed conditional formula uses the fiber support of the constructed kernel. [Rust](../../../code/rust/src/deficiency_lp/compression.rs) chooses the first positive-mass reference separately for each report, reuses the exact conditional row constructor, and replays every row in integer units. It returns the kernel, the normalized rational bound, and the first parameter at the maximum.

The [fixtures](../../../code/rust/tests/task_compression.rs) compare both bounds to the independent exact LP on 100 experiment pairs. They check the upper bound by a direct half-\(L^1\) calculation, including the worst parameter, and exercise an example with an unseen report and a strict gap between the reference and optimal errors.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test task_compression`.
