# Composition of finite experiment simulations

For a shared parameter set, let \(p_\theta,q_\theta,r_\theta\) denote experiment rows of the same probability mass. Let kernels \(A/D_1\) and \(B/D_2\) map the source alphabet to the intermediate alphabet and the intermediate alphabet to the target alphabet. The common intermediate ordering identifies the columns of \(A\) with the rows of \(B\). All numerators are nonnegative and each row sum equals its positive denominator.

The composed numerator is \(C_{ik}=\sum_j A_{ij}B_{jk}\). Its rows sum to \(D_1D_2\), and the equality \(p_\theta(AB)=(p_\theta A)B\) follows by interchanging finite sums. To bound error, write the scaled residuals \(u=p_\theta A-D_1q_\theta\) and \(v=q_\theta B-D_2r_\theta\). Then

\[
p_\theta C-D_1D_2r_\theta=uB+D_1v .
\]

At each output, \((uB)_+\le u_+B\) because \(B\) has nonnegative entries. Summing uses its row totals to give \(\sum_k (uB)_+(k)\le D_2\sum_j u_+(j)\). For balanced rows, positive residual mass is total variation in numerator units. Subadditivity of the positive part now gives the uniform composed bound

\[
E_C\le D_2E_1+D_1E_2 .
\]

Dividing by \(D_1D_2\) and by the common mass scale returns \(e_C\le e_1+e_2\) in probability units. Applying this construction to kernels with errors arbitrarily close to the two infima gives the directed triangle inequality for uniform deficiency. The [Lean declarations](../../../lean4/BoundedLoss.lean) check the supplied-kernel claims in integer units. The infimum argument is the written consequence above.

The [Rust implementation](../../../code/rust/src/bounded_loss.rs) checks the intermediate dimensions, checks both bounds against every supplied parameter row, and replays the composed bound on the original source and final target. Intermediate coordinate semantics and parameter ordering are supplied by the caller. The [fixtures](../../../code/rust/tests/deficiency_composition.rs) compare 9,216 cases against independently calculated residuals, check tightness and invalid later rows, and include a rectangular composition. [Archived experiment comparison](../../../atlas/archive/001_contextual_prediction_and_self_certification/contextual_prediction_monograph.md#62-statistical-experiment-simulation).

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test deficiency_composition`.
