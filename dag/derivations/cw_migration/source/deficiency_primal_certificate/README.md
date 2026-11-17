# Deficiency primal slack certificates

For source \(p_{\theta i}\), target \(q_{\theta j}\), and a supplied stochastic kernel \(K_{ij}/D\), take \(D>0\) and set

\[
d_{\theta j}=\sum_i p_{\theta i} K_{ij}-Dq_{\theta j}.
\]

Assume equal source and target total mass at each parameter. Row sums \(\sum_j K_{ij}=D\) imply \(\sum_j d_{\theta j}=0\). Thus the variation in simulated numerator units is \(\sum_j\max(d_{\theta j},0)=\tfrac12\sum_j |d_{\theta j}|\).

The constraints for a uniform error allowance \(\epsilon\) are

\[
d_{\theta j}\le u_{\theta j},\qquad -d_{\theta j}\le u_{\theta j},\qquad
\sum_j u_{\theta j}\le 2\epsilon \quad \text{for each }\theta.
\]

The two pointwise inequalities imply \(u_{\theta j}\ge |d_{\theta j}|\ge 0\). Summing them through the absolute value bound proves soundness. Conversely, any kernel within tolerance supplies a feasible row by taking the least coordinate slack \(u_{\theta j}=|d_{\theta j}|\). Thus these inequalities preserve the feasible kernel and error pairs when the slack variables are projected out. The certified tolerance is \(\epsilon/D\) in the original mass units and is divided by the common mass scale for probability units.

[Lean](../../../lean4/BoundedLoss.lean) checks the coordinate equivalence and both directions at exactly the supplied integer scales. The [Rust implementation](../../../code/rust/src/bounded_loss.rs) recomputes the residuals from the supplied original experiment vectors and the validated stochastic kernel. It checks dimensions, nonnegative masses and tolerance, equal totals within each comparison, both inequalities, and the budget for every row. The constructor of minimal slacks provides the converse witness.

The [tests](../../../code/rust/tests/primal_slacks.rs) compare 576 kernel and experiment pairs with independent variation calculations. They also cover nonminimal feasible slacks, mutations in a later row, unequal mass, malformed inputs, and exact arithmetic above machine width. The primal checker certifies feasibility for a supplied kernel. Optimality requires a matching lower bound or another proof of minimality. [Weighted-event certificates](../deficiency_event_certificates/README.md) · [Archived comparison plan](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/evidence/embedded_limits/extension_plan.md#3-extend-paper-001s-solver-to-experiment-comparison).

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test primal_slacks`.
