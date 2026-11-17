# Recovery bounds after perturbing an experiment

Take finite probability rows \(P_t,Q_t\) on the report and fine alphabets. Write \(P'_t,Q'_t\) for new rows on those same alphabets and with the same parameter indexing. Let \(G\) be the original minimax recovery error, verified by a matching recovery kernel \(K_*\) and a bounded Bayes decision problem with prior \(\pi\) and payoff \(u\). For a kernel \(K\), put \(e_t(K)=\operatorname{TV}(P_tK,Q_t)\) and \(e'_t(K)=\operatorname{TV}(P'_tK,Q'_t)\). Define
\[
c_t=\operatorname{TV}(P_t,P'_t)+\operatorname{TV}(Q_t,Q'_t).
\]

Split the new residual into the original residual, the simulated report change and the signed fine change. Subadditivity of the positive part and contraction of total variation under the same stochastic kernel give \(e'_t(K)\le e_t(K)+c_t\). Swapping old and new gives the reverse estimate. Applying the first estimate to \(K_*\) proves \(\max_t e'_t(K_*)\le G+\max_t c_t\).

For a fixed bounded decision rule, the absolute change in Bayes score is at most the prior-weighted variation of the experiment rows. This follows from the finite bounded-payoff inequality applied after taking the rule's conditional expectation, which remains in \([0,1]\). Taking the optimal rule first for one experiment and then for the other gives the same bound for the absolute change of the optimal score. Subtracting the report score from the fine score therefore bounds the new gap \(G'\) for the original prior and payoff by \(G'\ge G-\sum_t\pi_t c_t\).

When the new report is still a garbling of the new fine experiment, \(G'\ge0\). Writing \(\delta'\) for the new minimax error, the decision lower bound and the candidate upper bound give
\[
\max(0,G-\textstyle\sum_t\pi_t c_t)
   \le G'\le\delta'\le\max_t e'_t(K_*)\le
   \min(1,G+\max_t c_t).
\]
The sum is inside the maximum on the upper side, so the two largest changes need not come from the same parameter. The prior-weighted lower side discards changes at zero-prior rows.

For the point-mass fixture, three fine observations are grouped into \(\{0,1\}\) and \(\{2\}\). The exact deficiency is \(1/2\). A kernel uniform on the first group attains it and a balanced prior on parameters 0 and 1 certifies it. When the third parameter changes its fine observation from 2 to 0, the old prior still gives the same decision gap. The old kernel's worst error stays \(1/2\). Replaying both sides certifies the new optimum exactly, while the transported upper bound alone is one.

[Lean](../../../lean4/BoundedLoss.lean) checks the scaled row bound using the existing contraction lemma, the prior-weighted inequality, the decision-gap inequality, and the resulting bracket. The probability-scale derivation and the passage to optimal scores are above. [Rust](../../../code/rust/src/deficiency_lp/compression.rs) implements the bracket for a fixed deterministic reporting map. It accepts a separate common positive mass scale in each experiment, validates the original certificate, and recomputes both new bounds exactly. [Tests](../../../code/rust/tests/task_compression.rs) cover scale invariance, the zero-prior row, and 25 comparisons with independent exact LP solves.
