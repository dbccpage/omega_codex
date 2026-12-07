# Stochastic simulation and risk transfer

Fix finite input and output index lists, source mass \(p_{\theta i}\), and target mass \(q_{\theta j}\) with \(\sum_i p_{\theta i}=\sum_j q_{\theta j}\) for each parameter \(\theta\). Write a supplied row-stochastic kernel as \(K_{ij}/D\), with integer \(D>0\), \(K_{ij}\ge 0\), and \(\sum_j K_{ij}=D\). Define the simulated numerator \(s_{\theta j}=\sum_i p_{\theta i}K_{ij}\).

Each \(s_{\theta j}\) is nonnegative for nonnegative source mass. Interchanging the two finite sums gives

\[
\sum_j s_{\theta j}
=\sum_i p_{\theta i}\sum_j K_{ij}
=D\sum_i p_{\theta i}.
\]

Thus \(d_{\theta j}=s_{\theta j}-Dq_{\theta j}\) has sum zero. Its positive mass \(\sum_j(d_{\theta j})_+\) is half its \(L^1\) norm. If this positive mass is at most the same \(\epsilon\) for each parameter, then for every supplied loss numerator \(0\le L_{\theta j}\le B\),

\[
\left|\sum_j d_{\theta j}L_{\theta j}\right|\le B\epsilon.
\]

The proof applies the [sharp bounded-loss inequality](../bounded_loss_variation/README.md) after checking balance. For \(B>0\), the loss represented by \(L_{\theta j}/B\) gives a risk gap of at most \(\epsilon/D\) in the original mass units. If the two mass vectors represent probabilities with common mass scale \(M>0\), divide again by \(M\). The checker takes the kernel and tolerance as inputs. The infimum over kernels and the converse comparison theorem remain separate obligations.

[Lean](../../../lean4/BoundedLoss.lean) checks nonnegativity, the mass identity, and both sides of the risk bound. The algebraic mass identity also applies to signed entries with the stated row totals. The [Rust implementation](../../../code/rust/src/bounded_loss.rs) checks the positive denominator, stochastic rows, nonnegative masses, equal source and target totals, loss range, and shared tolerance in exact integer arithmetic. It returns the gap numerator, variation in simulated numerator units, and the attaining event for each supplied parameter. The original real-valued claim and its proof text are recorded separately. [Source §6.2](../../../atlas/archive/001_contextual_prediction_and_self_certification/contextual_prediction_monograph.md#62-statistical-experiment-simulation) · [Archived Lean](../../../atlas/archive/001_contextual_prediction_and_self_certification/lean4/EmbeddedQuantitative.lean).

The [Rust tests](../../../code/rust/tests/bounded_loss.rs) cover every two-by-two kernel with denominator three, every pair of two-coordinate distributions of mass five, and every loss pair with scale three. The 9,216 combinations compare output mass, variation, risk, and the attaining event against independent calculations. Other tests check shared-tolerance failure after a passing parameter, malformed inputs, empty inputs, and products beyond machine width.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test bounded_loss`.
