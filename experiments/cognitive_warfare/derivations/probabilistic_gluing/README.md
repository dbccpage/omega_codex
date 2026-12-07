# Exact probabilistic gluing repair on finite covers

The later archived draft defines \(\Phi_w(e)\) as the entrywise \(L_1\) distance to the marginals of a positive joint law and states that its zero set is the noncontextual models. The draft's CHSH calculation uses the unweighted sum over all context cells, with the probability scale retained. [Archived definition and CHSH calculation, lines 65–67 and 109–119](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

Let \(G\) be the finite nonempty set of global outcome words. Index each cell \(c\) by a context and a local outcome word. Its incidence coefficient \(A_{cg}\) is one when the restriction of \(g\) lands in that cell and zero otherwise. For a joint law \(q\ge0\), \(\sum_g q_g=1\), the predicted table is \(Aq\). The repair objective is
\[
\Phi_w(e)=\min_{q\in\Delta(G)}\sum_c |(Aq)_c-e_c|.
\]
The absolute values count probability differences over every cell. The formula has no division by the number of contexts or by two.

Over the reals the objective is continuous on the nonempty compact probability simplex and attains its minimum. With rational data, introducing the LP below gives a rational optimum: impose the upper bound supplied by any explicit feasible joint law. This bounds the auxiliary variables as well as the joint probabilities. The resulting bounded rational polytope has an optimal vertex, whose coordinates solve a nonsingular rational system of its active constraints. Lean in this derivation checks the exact rational objective and zero criterion for an attained optimum. The archived finite convex formulation supplies the general real attainment argument. [Archived compact simplex and finite LP](../../../atlas/archive/003_bell_positive_extensions_and_projection_residuals/lean4/Bell/LinearProgramming.lean).

## Equality form and certificates

For \(d_c=(Aq)_c-e_c\), take nonnegative \(t_c,u_c,v_c\) with
\[
 d_c-t_c+u_c=0,\qquad -d_c-t_c+v_c=0,\qquad B=\sum_c t_c.
\]
The two equalities hold with nonnegative slacks exactly when \(t_c\ge |d_c|\). Taking \(t_c=|d_c|\), \(u_c=t_c-d_c\), and \(v_c=t_c+d_c\) attains the true cost of each joint law. Hence minimizing \(B\) is equivalent to minimizing \(\Phi_w\). In particular an optimal budget is zero precisely when the model admits a positive joint law with the prescribed marginals. Any positive joint law with those marginals has a positive global atom. Each local restriction of that atom has positive probability, because the marginal includes that atom's weight and all other terms are nonnegative.

Rust clears the table denominators, builds this standard form, and reuses the repository's exact simplex and certificate replay. It checks nonnegative primal coordinates, primal equalities, dual inequalities, and zero gap. It then reconstructs the unscaled marginal table and recalculates its objective from the certified joint probabilities. The API returns the law, repaired marginals, and certificate, or a validation or resource-limit error. It can measure the distance even when the supplied normalized rows already disagree on their overlaps.

## Replay

The same exact solver obtains \(4/5\) for the later isotropic CHSH table and \(94/125\) for the earlier asymmetric one. Their full supports give deterministic minimum zero. A separate ternary example recovers a zero-cost joint law across reordered context scopes. The tests also check incompatible local marginals, certificate mutations, input shape, resource limits, and empty scopes. [Specialized CHSH derivation](../rational_chsh_gluing/README.md). [Deterministic support derivation](../finite_support_gluing/README.md).

[Lean proof](../../../lean4/WeightedProfileDefect.lean) · [Rust implementation](../../../code/rust/src/deficiency_lp/probabilistic_gluing.rs) · [Rust tests](../../../code/rust/tests/probabilistic_gluing.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test probabilistic_gluing
~~~
