# Fixed-prior recovery of arbitrary rows after complete erasure

Let the fine rows \(p_t\) have common mass \(M>0\). A constant report has a single recovered row \(q\) of mass \(M\). Give each parameter a nonnegative prior weight \(w_t\) with \(W=\sum_t w_t>0\). The weighted variation error in probability units is

\[
1-\frac{1}{MW}\sum_x F_x(q_x),\qquad
F_x(z)=\sum_t w_t\min(z,p_t(x)).
\]

This follows from the [overlap identity](../uniform_support_erasure/README.md) using the actual target mass at each coordinate. The sum of coordinate overlaps is the common mass minus the positive residual mass.

For coordinate \(x\), split the interval from zero to its largest positive-prior target mass into layers at the distinct positive-prior target masses. A layer \((a,b]\) has width \(b-a\) and slope \(s=\sum_{t:p_t(x)\ge b} w_t\). Between adjacent breakpoints, each contributing row either reaches \(b\), adding its prior weight per unit recovered, or ends at or before \(a\), adding zero. The overlap at a coordinate is the sum of these gains over the filled prefix. Beyond the last breakpoint the additional slope is zero.

Sort all positive-slope layers in decreasing order and fill them until the total allocation is \(M\). They have enough capacity because their coordinate maxima dominate any one positive-prior row. Along each coordinate, slopes strictly decrease between successive distinct breakpoints. Thus the global order fills a prefix at every coordinate, even when different coordinates tie. The resulting layer allocation represents a valid recovered law.

For optimality, let \(\tau\) be the slope of the last layer used. Subtract \(\tau\) from every layer slope. Every layer above the threshold is full and every layer below it is empty. These choices maximize the adjusted score term by term, including against any recovered law that allocates mass beyond a positive-prior maximum. The zero-slope tails of each coordinate can be included up to \(M\) in the comparison. Every candidate allocates total mass \(M\), so adding back \(\tau M\) does not change the comparison. Equal-size uniform supports have one positive layer per coordinate and recover the [top-inclusion rule](../prior_support_erasure/README.md).

For integer input rows the widths and the budget are integers. Filling the last layer may use less than its full width, and the recovered numerators are still integers with common denominator \(M\). The argument also applies to real rows and priors.

[Lean](../../../lean4/BoundedLoss.lean) checks the gain on a breakpoint interval for each row, its weighted sum, and the variable-width threshold inequality in integer units. [Rust](../../../code/rust/src/deficiency_lp/support_erasure.rs) evaluates the allocation exactly, breaking cross-coordinate ties by smaller index, and returns the recovered kernel and rational error. The [tests](../../../code/rust/tests/task_compression.rs) compare with exhaustive integer allocations and the independently formulated full weighted LP on 26 priors. They also exercise repeated breakpoints, a partially filled final layer, zero weights, and large weights.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test task_compression`.
