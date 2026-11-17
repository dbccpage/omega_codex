# Classification bounds for report recovery

Let \(p_t(x)\) be finite fine observation rows of common mass \(M>0\). A deterministic report \(r\) gives rows \(P_t(y)=\sum_{x:r(x)=y}p_t(x)\). For nonnegative prior weights \(w_t\) with sum \(W>0\), the optimal probability of correctly predicting the parameter under the prior \(w/W\) is

\[
A(p,w)=\frac{1}{MW}\sum_x\max_t w_t p_t(x).
\]

Conditioning on an observation gives an independent maximization. A randomized prediction averages the possible scores, and choosing a maximizing label attains the maximum. On each report fiber, the weighted sum for its best single label is bounded by the sum of the pointwise fine maxima. Therefore \(G(w)=A(p,w)-A(P,w)\ge0\).

Fix any stochastic recovery from reports to fine observations. Compose it with an optimal fine classifier. For parameter \(t\), the event that this classifier predicts \(t\) changes in probability by at most the row total variation error of recovery. The composed classifier is admissible on reports, so its probability of success is at most \(A(P,w)\). Averaging the row inequalities under \(w/W\) proves

\[
0\le G(w)\le\delta_{w/W}(P,p)\le\delta(P,p),
\]

where the first deficiency minimizes prior-weighted variation and the second minimizes worst-row variation. Both permit kernels that move mass across report fibers. The Lean proof checks the uniform result using the existing weighted-event lower bound. The same argument with row allowances \(\epsilon_t\) gives the prior-weighted bound by \(\sum_t w_t\epsilon_t/W\).

## Two three-parameter examples

For three distinct fine point masses merged into one report, the uniform prior gives \(G=2/3\). Recovery by the uniform law gives row errors \(2/3\), hence the bound is exact. Every pair alone has deficiency \(1/2\). Priors supported on two parameters recover the testing gaps from the [binary calculation](../binary_report_deficiency/README.md). A prior with three positive weights can give a strictly larger gap.

For a strict comparison in the other direction, take fine rows

\[
(0,1,1),\qquad (1,0,1),\qquad (1,1,0)
\]

of mass two and merge their three observations into one report. By permutation symmetry label the prior weights \(a\ge b\ge c\ge0\). The three fine maxima sum to \(2a+b\), and the report maximum is \(2a\). Thus the gap is \(b/[2(a+b+c)]\), at most \(1/4\) with equality at \(a=b>0,c=0\).

Every recovery emits some law \(k=(k_0,k_1,k_2)\). Row \(t\) assigns probability zero to coordinate \(t\), so its recovery error is at least \(k_t\). The largest error is at least \(1/3\) since the \(k_t\) sum to one. The uniform law attains \(1/3\) on all three rows. Under the uniform prior, the payoff that rewards predicting an index other than the true parameter attains the same \(1/3\) gap. With a fine observation \(x\), predicting label \(x\) scores one because \(x\) is absent from that label's row. The report gives success \(2/3\) for every action. This separates the optimized correct-label score from the full [bounded decision comparison](../deficiency_decision/README.md).

## Evidence

[Lean](../../../lean4/BoundedLoss.lean) checks the report-fiber pooling inequality and bounds the score gap of a supplied fine classifier against any recovery. It also checks the triangle's sorted-prior inequality, the lower bound obtained by charging each excluded coordinate to its row, and the exact uniform-kernel error in integer units.

[Rust](../../../code/rust/src/deficiency_lp/compression.rs) computes both Bayes scores and their gap exactly for a supplied prior. The [tests](../../../code/rust/tests/task_compression.rs) compare both examples with certified LP optima, check the full decision witness in the strict triangle case, and exercise a sparse prior, an unseen report, and malformed weights.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test task_compression`.
