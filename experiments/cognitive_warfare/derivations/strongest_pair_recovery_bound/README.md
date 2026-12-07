# Strongest two-row recovery bound

For two fine experiment rows \(p,q\) of mass \(M>0\) and their reported rows \(P,Q\), take \(V_+(z)=\sum_i\max(z_i,0)\). Homogeneity lets us write the [two-row recovery bound](../report_recovery_lower_bound/README.md) with one normalized weight \(s\in[0,1]\):

\[
g(s)=\frac{V_+(sp-(1-s)q)-V_+(sP-(1-s)Q)}{M}.
\]

The second positive mass is affine on each closed interval between adjacent report-coordinate roots. A coordinate \(sP(y)-(1-s)Q(y)\) with \(P(y)+Q(y)>0\) has root \(Q(y)/(P(y)+Q(y))\). When both entries are zero it contributes zero on the entire interval. The first positive mass is convex because each positive part is the maximum of zero and an affine function. Subtracting an affine function preserves convexity on each such interval. Therefore the largest gap on the interval occurs at an endpoint, including when a fine coordinate changes sign inside it.

The weights zero and one yield zero gap, so a positive optimum occurs at an interior report root. Equivalently, evaluate weights \(a=Q(y)\) and \(b=P(y)\) in integer numerator units at every report with both masses positive. Swapping the parameter order and reversing the weights negates both signed rows. Pooling preserves their common signed total, so this negation preserves the positive-mass gap. Unordered pairs therefore suffice.

The resulting maximum lower-bounds uniform reverse deficiency over all recovery kernels. It is positive exactly when exact report recovery fails, by the [conditional criterion](../report_sufficiency/README.md) and strict cancellation in a mismatched fiber. For more than two parameters this bound can be strictly below the optimum. Three merged point masses give pair bound \(1/2\) and uniform deficiency \(2/3\).

[Lean](../../../lean4/BoundedLoss.lean) checks affine positive mass for sign-stable endpoints, the interpolated gap inequality in integer units, the normalized endpoint bound, and sign invariance. The reduction to finitely many roots follows from the interval argument above. [Rust](../../../code/rust/src/deficiency_lp/compression.rs) computes the report rows once and searches the roots with exact rational comparisons. It returns the maximizing pair and report and their replayable witness. A zero maximum yields no positive witness.

The [tests](../../../code/rust/tests/task_compression.rs) cross-check the maximum with a rational grid on a three-parameter fixture and verify that it improves \(1/20\) to \(1/2\). For 100 small experiment pairs they check against the exact recovery criterion and the independently solved reverse LP.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test task_compression`.
