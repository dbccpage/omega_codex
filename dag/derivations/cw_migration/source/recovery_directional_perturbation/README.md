# Signed payoff changes in recovery certificates

Let \(G\) be a matching decision gap for an original experiment with fine laws \(Q\), report laws \(P\), prior \(\pi\), and payoff \(u_t(a)\in[0,1]\). Fix an original fine Bayes rule \(a_Q(i)\). For changed laws \(Q'\) and \(P'\) on the same alphabets define
\[
D_Q=\sum_{ti}\pi_t\bigl[Q'_t(i)-Q_t(i)\bigr]u_t(a_Q(i)),
\qquad
D_P=\sum_y\max_a\sum_t\pi_t\bigl[P'_t(y)-P_t(y)\bigr]u_t(a).
\]
The max in \(D_P\) gives the largest change of score over report decision rules, since an action can be selected independently at each report. The new fine optimum is at least its old value plus \(D_Q\), by evaluating \(a_Q\). For the new report optimum, choose a new maximizing rule and write its score as its old score plus its change. The first term is bounded by the old optimum and the second by \(D_P\). Hence the new decision gap \(G'\) satisfies \(G'\ge G+D_Q-D_P\).

For a balanced signed row and a payoff in \([a,b]\), subtract \(a\) from every entry, which leaves its signed score unchanged. The bounded-loss inequality then gives absolute score change at most \((b-a)\operatorname{TV}\). Apply this to the selected payoffs on each fine row and to the payoffs of any report rule. In particular \(D_Q\ge-\sum_t\pi_t\operatorname{TV}(Q_t,Q'_t)\) and \(D_P\le\sum_t\pi_t\operatorname{TV}(P_t,P'_t)\). With a fixed deterministic report map, \(G'\ge0\). Thus the directional lower bound \(\max(0,G+D_Q-D_P)\) is at least the earlier distance-only bound and at most the exact replayed decision gap. The original recovery kernel remains a separate upper certificate.

A positive-prior row of a matching positive-gap certificate has nonzero recovery error. Its balanced fine residual has both signs, so the preceding [optimality conditions](../recovery_optimality_conditions/README.md) force the chosen payoffs on that row to include both zero and one. The gain here comes from retaining signed score changes on the actual laws.

For complete erasure of two point laws at fine outputs 0 and 1, use equal prior and the two classification actions. Add a third output of zero original mass. Both actions tie there, so the fixed lowest-index rule chooses the parameter-zero action. Moving all mass in parameter zero from output 0 to output 2 changes that row's fine law by variation one and preserves both signed score terms. The distance-only lower bound falls from \(1/2\) to zero. The directional bound and the recomputed decision gap both stay at \(1/2\).

[Lean](../../../lean4/BoundedLoss.lean) checks the balanced payoff shift and oscillation estimate, the bound on optimal report improvement, and the resulting signed gap inequality. [Rust](../../../code/rust/src/deficiency_lp/compression.rs) returns the new bound alongside the distance-only and exact replay bounds. Differing experiment mass scales are cross-multiplied before evaluating signed scores. [Tests](../../../code/rust/tests/task_compression.rs) verify the strict improvement fixture and compare the chain of bounds to exact solves on the previous 25 perturbed experiments.
