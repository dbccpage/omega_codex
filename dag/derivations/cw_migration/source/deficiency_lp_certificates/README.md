# Deficiency LP optimality certificates

Use source and target masses \(p_{\theta i}\) and \(q_{\theta j}\) with one positive mass scale \(M\), the same total for every row in both experiments. Let \(x_{ij}\ge0\) be the kernel, \(e\ge0\) the uniform error in mass units, and \(u_{\theta j}\ge0\) the absolute-residual allowances. Minimize \(e\) subject to the following equalities, with nonnegative additional variables \(a_{\theta j}, b_{\theta j}, r_\theta\).

\[
\sum_j x_{ij}=1,\qquad
\sum_i p_{\theta i}x_{ij}-u_{\theta j}+a_{\theta j}=q_{\theta j},\qquad
-\sum_i p_{\theta i}x_{ij}-u_{\theta j}+b_{\theta j}=-q_{\theta j},
\qquad \sum_j u_{\theta j}-2e+r_\theta=0.
\]

Eliminating the added variables gives the two signed inequalities and the row budget. An inequality \(v\le h\) supplies the nonnegative variable \(h-v\), which proves the reverse conversion. The [primal slack equivalence](../deficiency_primal_certificate/README.md) explains why eliminating the slacks gives precisely the kernels and error bounds for uniform total variation. The optimum in probability units is \(e/M\).

Write the resulting program as \(Az=b,\ z\ge0,\ \min c^\top z\). The dual witness \(y\) satisfies \(A^\top y\le c\) and can have signed coordinates. For any feasible \(z\),

\[
b^\top y = (Az)^\top y = z^\top(A^\top y) \le c^\top z.
\]

Equality of a feasible primal and dual objective proves optimality. In [Lean](../../../lean4/BoundedLoss.lean), integer primal and dual numerators may use different denominators. Weak duality is checked after cross multiplication, and a second theorem cancels the common positive dual denominator to compare the accepted primal to any feasible scaled candidate. The displayed proof also applies to real vectors.

The [Rust verifier](../../../code/rust/src/deficiency_lp.rs) builds the sparse matrix from the original experiments, checks primal nonnegativity and balance, checks every dual column, and requires equal objectives by cross multiplication. It extracts the kernel and directly rechecks the supplied absolute slacks and budget on the original input. The [tests](../../../code/rust/tests/deficiency_lp.rs) check the optimum \(1/2\) for binary erasure with mass scale five and different primal and dual denominators, zero error for a noisy garbling, and rejection of altered objectives, witnesses, denominators, and experiment coefficients.

The verifier accepts supplied certificates from the [exact finite deficiency solver](../deficiency_simplex/README.md) or another producer. [Archived simplex certificate](../../../atlas/archive/001_contextual_prediction_and_self_certification/lean4/Simplex.lean) · [Archived comparison plan](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/evidence/embedded_limits/extension_plan.md#3-extend-paper-001s-solver-to-experiment-comparison).

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test deficiency_lp`.
