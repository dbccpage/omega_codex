# A replayable decision certificate for priced recovery

At a terminal [priced overlap LP](../priced_recovery_columns/README.md), take the verified dual numerators at common positive scale \(D\). Write \(-a_{tx}\) and \(-b_{tx}\) for the recovery and target cap prices, \(\lambda_j\) for the report normalization prices, and \(w_t\) for the row budget prices. Use zero cap prices on omitted zero target cells. The surplus and allowance columns give \(a,b,w\ge0\) and \(W=\sum_t w_t\le D\). On a positive target cell, the overlap column gives \(w_t\le a_{tx}+b_{tx}\).

Set the weighted payoff of action \(x\) at parameter \(t\) to \(v_{tx}=\min(a_{tx},w_t)\). This is in \([0,w_t]\), and \(w_t-v_{tx}\le b_{tx}\) on every positive target cell. Pad the first prior weight by \(D-W\), leaving \(v\) fixed. The resulting decision problem uses the fine alphabet as its action set, with prior given by the padded weights divided by \(D\). At a positive prior weight, divide \(v\) by that weight to obtain the bounded payoff. A zero prior weight has zero payoff.

On a report \(j\), the score of each action \(x\) is at most \(\sum_t r_{tj}a_{tx}\le-\lambda_j\) by full pricing feasibility. The fine identity rule scores at least \(MW-\sum_{t,x}p_t(x)b_{tx}\), because its lost score relative to \(MW\) is bounded by the target-cap charges. Thus the optimal fine score minus optimal report score is at least

\[
MW-\sum_{t,x}p_t(x)b_{tx}+\sum_j\lambda_j .
\]

This is the overlap LP dual objective in numerator units. Divide by \(MD\) to obtain a probability gap. The [bounded decision comparison](../deficiency_decision/README.md) gives the reverse inequality against any feasible recovery's worst-row variation error. A matching overlap LP solution therefore gives an attaining decision certificate.

The certificate can be replayed without the LP or its history. Validate the stochastic kernel, experiment shapes, prior weights, and payoff bounds. Recompute the two optimal Bayes scores by choosing the best action separately at each observation. Recompute the kernel's worst-row variation error on the original rows. Exact equality is sufficient to certify the uniform recovery optimum, even for a payoff table supplied by an independent method.

[Lean](../../../lean4/BoundedLoss.lean) checks the clipping inequalities, preservation of report score bounds, and the fine identity score inequality in exact integer units. [Rust](../../../code/rust/src/deficiency_lp/compression.rs) exports the witness from the terminal priced recovery solution and checks its gap independently of the LP. The public verifier accepts arbitrary nonempty finite action tables. [Tests](../../../code/rust/tests/task_compression.rs) verify agreement with full LP optima on 31 subfamilies and reject malformed payoff bounds, a weaker decision problem, a suboptimal kernel, and an incorrectly shaped kernel.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test task_compression --test deficiency_decision`.
