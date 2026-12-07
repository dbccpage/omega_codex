# Decision witnesses for finite deficiency

Let \(p_{\theta i},q_{\theta j}\) be finite rational experiments represented by nonnegative integers of common row mass \(M>0\). The [standard-form deficiency LP](../deficiency_lp_certificates/README.md) has a unit cost on the error variable and zero on the remaining variables. Use an independently certified primal and dual optimum, and write the integer dual numerators as \(\lambda_i\) for the stochastic-row equalities, \(a_{\theta j},b_{\theta j}\) for the two residual equalities, and \(t_\theta\) for the parameter budgets. Let \(D>0\) be the dual denominator.

The dual inequalities on the surplus and absolute-residual variables give \(a,b\le0\) and \(t_\theta\le a_{\theta j}+b_{\theta j}\). Set

\[
w_\theta=-2t_\theta,\qquad h_{\theta j}=a_{\theta j}-b_{\theta j}-t_\theta.
\]

Then \(0\le h_{\theta j}\le w_\theta\), and the error column gives \(\sum_\theta w_\theta\le D\). Allocate any unused weight to the first parameter while keeping \(h\) fixed. The resulting prior is \(w_\theta/D\) with the updated weights, and the payoff for action \(j\) is \(h_{\theta j}/w_\theta\) where the weight is positive. At zero weight use payoff zero. The actions are the target observations.

For the unshifted payoff numerator \(a-b\), the kernel columns give

\[
\lambda_i+\sum_\theta p_{\theta i}(a_{\theta j}-b_{\theta j})\le0.
\]

Every source rule therefore scores at most \(-\sum_i\lambda_i\) in unshifted units. The target identity rule scores \(\sum_{\theta j}q_{\theta j}(a_{\theta j}-b_{\theta j})\). Their difference is at least the dual objective numerator. The shift by \(-t_\theta\) adds the same constant to every source and target rule because their parameter-row masses agree, so the lower bound persists for \(h\).

For the other direction, take any target decision rule and apply it after a feasible source-to-target kernel. The payoff averaged over that rule remains bounded, so the variation allowance controls its gap at each parameter. Averaging over the prior bounds the target's optimal Bayes advantage by the certified primal objective in probability units. With matching objectives, the two bounds force equality. The maximal Bayes payoff gap over priors and bounded decision problems thus equals the uniform deficiency whenever the finite LP has a certified optimum. Equivalently, an experiment that is within \(\epsilon\) of the target in every such Bayes decision problem has directional deficiency at most \(\epsilon\). A single fixed prior tests its own comparison.

[Lean](../../../lean4/BoundedLoss.lean) verifies the payoff range, shift, upper bound for a supplied target payoff table, and the deterministic source lower bound from kernel columns. The prior construction and comparison of both optimal Bayes scores are the written argument above. In [Rust](../../../code/rust/src/deficiency_lp/decision.rs), the original LP verifier checks the certificate first. The extractor computes both optimal scores by maximizing over actions separately for each observation. A randomized rule averages deterministic scores and cannot improve either value. The exact payoff gap must equal the verified LP objective before a witness is returned.

The [tests](../../../code/rust/tests/deficiency_decision.rs) independently enumerate all deterministic rules for 81 small binary experiment pairs and for the three disjoint target example. They also verify padding of zero prior mass and rejection of a mutated certificate. [Archived comparison plan](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/evidence/embedded_limits/extension_plan.md#3-extend-paper-001s-solver-to-experiment-comparison).

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test deficiency_decision`.
