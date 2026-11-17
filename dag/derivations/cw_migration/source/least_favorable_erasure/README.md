# Least-favorable priors from the erasure layer LP

For a constant report, let \(M>0\) be the common fine row mass. Use the [layer LP](../minimax_erasure_layers/README.md) with layer capacities \(b_\ell\), fills \(z_\ell\), and coverage entries \(A_{t\ell}\in\{0,1\}\). Its equality rows are \(z_\ell+d_\ell=b_\ell\), \(\sum_\ell z_\ell=M\), and \(\sum_\ell A_{t\ell}z_\ell+h-s_t=M\). All primal variables are nonnegative, and the objective is to minimize \(h\).

Let \(a_\ell,\lambda,w_t\) be the dual prices of the capacity, mass, and parameter rows. Dual feasibility on \(d_\ell,s_t,h\) gives \(a_\ell\le0\), \(w_t\ge0\), and \(W=\sum_t w_t\le1\). The fill columns give

\[
a_\ell+\lambda+\sum_t w_t A_{t\ell}\le0 .
\]

Multiplying by the nonnegative fills, using \(z_\ell\le b_\ell\), and summing shows that the overlap captured under weights \(w\) is at most \(-\sum_\ell a_\ell b_\ell-\lambda M\). Thus every feasible fill has weighted error numerator at least the dual objective \(MW+\lambda M+\sum_\ell a_\ell b_\ell\). If the primal and dual optima match at \(h_*\), this lower bound is \(h_*\). The cap-and-refill reduction carries the lower bound to every recovered law because it improves every row before forming prefix fills.

Put any missing mass \(1-W\) on the first parameter. Each row error is nonnegative, so the resulting prior still bounds the weighted error below by \(h_*/M\) in probability units. The minimax law has each error at most \(h_*/M\), and its prior-weighted error is at most the same value. The two inequalities establish that this prior is least favorable, including when \(h_*=0\). Every positively weighted parameter of a minimizing law must attain its worst-row error when the two values match.

[Lean](../../../lean4/BoundedLoss.lean) checks the cap and mass price bound, its conversion to a weighted error bound, and preservation under nonnegative padding in integer numerator units. The derivation above uses the dual equations with rational or real prices.

[Rust](../../../code/rust/src/deficiency_lp/support_erasure.rs) extracts the parameter prices from the verified exact LP, pads the integer numerators to their common denominator, and independently replays the resulting prior with the [fixed-prior layer allocator](../prior_erasure_marginals/README.md). It returns the minimax law and weights only when their two certified values agree. The [tests](../../../code/rust/tests/task_compression.rs) also compare weighted errors of the returned law on 63 subfamilies and use the full weighted deficiency LP on positive-error and zero-error experiments.
