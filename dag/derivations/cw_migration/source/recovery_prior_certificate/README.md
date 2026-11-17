# Least-favorable priors from a matching decision certificate

Let \(P\) be the reported experiment and \(Q\) the fine experiment, both in probability units. Take a prior \(\pi\) and a finite payoff table with payoffs in \([0,1]\). Let \(G\) denote the difference between optimal Bayes scores for \(Q\) and \(P\). For a recovery kernel \(K\), write \(e_t(K)=\operatorname{TV}((PK)_t,Q_t)\).

Choose a fine decision rule attaining the fine score. Applying this rule after recovery is an admissible report decision rule, so its score is at most the optimal report score. In each parameter row the selected payoff as a function of the fine observation stays in \([0,1]\). The bounded-loss inequality therefore gives

\[
G\le\sum_t\pi_t e_t(K)
\]

for every recovery kernel. This is the prior-weighted version of the decision bound.

Suppose a kernel \(K_*\) and the decision certificate match at \(G=E=\max_t e_t(K_*)\). Then

\[
G\le\sum_t\pi_t e_t(K_*)\le E=G .
\]

Consequently \(K_*\) minimizes both prior-weighted and worst-row error and \(\pi\) is least favorable for unrestricted recovery. Every positively weighted row attains \(E\), since \(\sum_t\pi_t(E-e_t(K_*))=0\) and each term is nonnegative.

For complete erasure of fine laws \((1,0),(1/2,1/2),(0,1)\), the uniform recovered law has errors \(1/2,0,1/2\). Any matching prior gives the middle row zero weight. The priced solver returns equal positive weights on the two outer rows.

[Lean](../../../lean4/BoundedLoss.lean) checks the sum of the rowwise payoff bounds, the matching-gap argument in common units, and the assertion about support on worst rows. [Rust](../../../code/rust/src/deficiency_lp/compression.rs) recomputes both decision scores and the row errors directly, checks that the weighted mean, worst row, and gap agree exactly, and returns the row error profile and shared optimum. The existing decision witness entry point uses the same replay and keeps its return type.

The [tests](../../../code/rust/tests/task_compression.rs) compare the weighted optimum for the extracted prior against independently solved full LPs on 31 subfamilies and exercise the strictly easier middle row.
