# Exact repair on a cover with a common separator

The archive measures joint repair by the total entrywise \(L_1\) distance between observed context tables and the marginals of a probability law. Allowing weights \(c_i\ge0\) includes that objective at \(c_i=1\). This derivation assumes a common shared scope \(S\) and disjoint private scopes \(A_i\). [Archived objective, line 67](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

Write context \(i\)'s observed table as \(P_i(s,a_i)\), separator law as \(m_i(s)\) and any candidate joint law's separator marginal as \(t\). The cost at context \(i\) is at least \(\sum_s|t(s)-m_i(s)|\) by marginal contraction. Conversely choose the observed conditional \(K_i(a_i\mid s)\) for \(m_i(s)>0\), and a point mass on an arbitrary private outcome word for \(m_i(s)=0\). The factored joint \(t(s)\prod_i K_i(a_i\mid s)\) is a probability law. It realizes \(t(s)K_i(a_i\mid s)\) at context \(i\). Its fiberwise difference from the observed table is \((t(s)-m_i(s))K_i(a_i\mid s)\), so the absolute differences sum to \(|t(s)-m_i(s)|\). These lower and upper bounds prove
\[
\min_J\sum_i c_i\|J|_{S\cup A_i}-P_i\|_1
=\min_{t\in\Delta(S)}\sum_s F_s(t(s)),
\qquad F_s(x)=\sum_i c_i|x-m_i(s)|.
\]

The Rust algorithm creates the linear segments on \([0,1]\) for each \(F_s\). A segment starts at slope \(-\sum_i c_i\) before crossing any breakpoint. At \(m_i(s)\) the slope increases by \(2c_i\). The slopes are nondecreasing within each cell. Sort them globally, keeping equal-slope segments of a cell in their original order. Assign one unit of mass across the sorted segment widths, truncating the last segment as needed. The last used slope \(\rho\) then lies above the left derivative wherever \(t(s)>0\) and below the right derivative wherever \(t(s)<1\). Rust recomputes these inequalities from the original separator observations.

The verified derivatives imply \(F_s(x)\ge F_s(t(s))+\rho(x-t(s))\) for every \(x\in[0,1]\). Sum at the cells of any normalized candidate and the terms involving \(\rho\) cancel. Lean checks the one-sided slopes, their extension to a common supporting slope, cancellation on the simplex, and the conditional-product lower and upper bounds connecting the reduced and full problems.

The Rust fixtures check a ternary example against the full exact LP and replay all joint atoms to recover both normalization and the three repaired marginals. Its separate coordinatewise medians all vanish, while the simplex optimum costs four at unit weights. A second weighting gives cost six and a unique separator concentrated on the third outcome. Other checks cover zero-weight contexts, altered scope order, zero fibers, invalid private overlap, an empty cover, and a 130-measurement ambient space without a global table.

[Lean proof](../../../lean4/WeightedProfileDefect.lean) · [Rust implementation](../../../code/rust/src/deficiency_lp/probabilistic_gluing/common_separator.rs) · [Rust tests](../../../code/rust/tests/probabilistic_gluing.rs) · [Two-context repair](../two_context_probabilistic_repair/README.md) · [Full exact LP](../probabilistic_gluing/README.md)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test probabilistic_gluing
~~~
