# Prior-weighted finite deficiency

Let \(w_\theta\ge0\) be integer prior weights with \(W=\sum_\theta w_\theta>0\). For experiments normalized at a common mass scale \(M>0\), the fixed-prior objective is

\[
\delta_w(E,F)=\inf_K \sum_\theta \frac{w_\theta}{W}
  \operatorname{TV}(KE_\theta,F_\theta).
\]

The LP keeps the two signed residual constraints for each parameter and substitutes one weighted budget for the uniform row budgets. With absolute-residual slacks \(u_{\theta j}\), minimize \(e\) subject to \(\sum_{\theta j}w_\theta u_{\theta j}\le 2e\) in experiment mass units. The signed inequalities give \(u_{\theta j}\ge |d_{\theta j}|\) for the simulated residual \(d_{\theta j}\). Because each residual row sums to zero, its absolute sum is twice its variation. Taking the absolute residual at each coordinate gives the least feasible slacks and the reverse implication. Divide the optimized mass-unit objective by \(MW\) to get the display above. For each kernel a nonnegative normalized average is at most its maximum, so \(\delta_w\le\delta\).

For binary erasure, both parameters have the same single source observation, while the targets are \(\delta_0\) and \(\delta_1\). A simulated row with left and right numerators \(l,r\) at denominator \(D=l+r>0\) incurs weighted error \((w_0r+w_1l)/(DW)\). The numerator is at least \(\min(w_0,w_1)D\), with equality by always selecting a target of greatest prior weight. Thus \(\delta_w=\min(w_0,w_1)/W\), strictly below the [uniform deficiency of one half](../deficiency_event_certificates/README.md) whenever the two weights differ.

The weighted program's shared budget has dual numerator \(t\) at scale \(S>0\). The absolute slack column gives \(tw_\theta\le a_{\theta j}+b_{\theta j}\) for nonpositive signed-residual prices \(a,b\). The objective column gives \(-2t\le S\). Therefore \(h_{\theta j}=a_{\theta j}-b_{\theta j}-tw_\theta\) lies in \([0,Sw_\theta]\). With prior \(w_\theta/W\) and payoff \(h_{\theta j}/(Sw_\theta)\) at positive weight, the [decision-witness argument](../deficiency_decision/README.md) applies under this same prior. In the payoff upper bound, sum the parameterwise error times its prior weight. In the dual lower bound, the per-parameter constant shift still cancels. Matching objectives certify the exact fixed-prior Bayes payoff gap. Zero-weight parameters contribute zero.

[Lean](../../../lean4/BoundedLoss.lean) checks the weighted slack equivalence, comparison with the uniform allowance, payoff range, and binary lower bound and attainment identity. The [Rust LP](../../../code/rust/src/deficiency_lp.rs) and [decision extractor](../../../code/rust/src/deficiency_lp/decision.rs) replay weighted certificates and Bayes scores against the original experiments. The [fixtures](../../../code/rust/tests/prior_deficiency.rs) check 35 binary prior pairs, all deterministic rules for two rectangular alphabets under four priors, and rejection of malformed or changed priors. The comparison of optimal Bayes scores is the written consequence of the bounds above. [Archived comparison plan](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/evidence/embedded_limits/extension_plan.md#3-extend-paper-001s-solver-to-experiment-comparison).

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test prior_deficiency`.
