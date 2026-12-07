# Fixed-prior point recovery

Let \(c:X\to Y\) be a surjection between finite nonempty alphabets. The fine observation at parameter \(x\) is \(\delta_x\), and its report is \(\delta_{c(x)}\). Give the fine points nonnegative weights \(w_x\) with total \(W>0\). A recovery kernel supplies one probability row \(k_y\) on \(X\) for each report \(y\).

The [point-mass variation identity](../point_fiber_deficiency/README.md) gives error \(1-k_{c(x)}(x)\) at each parameter. Write \(F_y=c^{-1}(y)\) and \(b_y=\max_{x\in F_y}w_x\). The weighted success mass assigned to a fiber is at most \(b_y\), since

\[
\sum_{x\in F_y}w_xk_y(x)
\le b_y\sum_{x\in F_y}k_y(x)\le b_y.
\]

Choose a point \(x_y\) with \(w_{x_y}=b_y\) and put the entire recovery row on it. This attains the bound in every fiber, including fibers of zero prior weight. The exact fixed-prior reverse deficiency is therefore

\[
\delta_w(\text{reported experiment},\text{fine experiment})
=1-\frac{\sum_y b_y}{W}.
\]

This formula describes the same point-mass experiment as the [uniform recovery result](../point_fiber_deficiency/README.md), whose value depends on the largest fiber size. In particular, a prior uniform on one largest fiber makes the fixed-prior value equal to the uniform one. A prior supported on at most one point in each report fiber gives zero fixed-prior loss.

[Lean](../../../lean4/BoundedLoss.lean) checks the fiber bound for a supplied numerator row, the error of a deterministic choice counted once in its fiber, and the summed lower bound for arbitrary candidate denominators. The proof above uses one enumeration of each fiber and the row-mass condition. [Rust](../../../code/rust/src/deficiency_lp/compression.rs) constructs the deterministic kernel and the exact ratio, choosing the smallest fine index at ties. The [tests](../../../code/rust/tests/task_compression.rs) replay the result against exact weighted LP optima for all 80 nonzero weight vectors with entries from zero through two on a four-point partition. Further cases check unequal fiber sizes, zero-weight fibers, invalid priors, and weights beyond machine width. [Archived comparison plan](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/evidence/embedded_limits/extension_plan.md#3-extend-paper-001s-solver-to-experiment-comparison).

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test task_compression`.
