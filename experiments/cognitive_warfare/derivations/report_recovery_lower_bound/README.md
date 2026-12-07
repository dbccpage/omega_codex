# A lower bound on report recovery error

Let \(p,q\) be two fine experiment rows of common positive mass \(M\) and \(P,Q\) their deterministic report rows. Fix a report label \(y\), and put \(a=Q(y)\) and \(b=P(y)\). Write \(V_+(x)=\sum_i\max(x_i,0)\) for the positive mass of a signed row. Define

\[
G=V_+(ap-bq)-V_+(aP-bQ).
\]

The signed row \(ap-bq\) pools to \(aP-bQ\), so \(G\ge0\). It has sum zero within the chosen report fiber. A difference in the conditional laws at that report gives a nonzero entry in the fiber, and hence a positive entry because the fiber sum is zero. Pooling that fiber loses strictly positive mass, giving \(G>0\).

For any stochastic recovery \(K\), define the residuals \(e_p=p-PK\) and \(e_q=q-QK\). They are balanced. If the recovery error in probability units is at most \(\eta\) on both rows, these residuals and their negatives have positive mass at most \(M\eta\). The identity

\[
ap-bq=(aP-bQ)K+ae_p-be_q
\]

and contraction of positive mass under \(K\) give \(G\le V_+(ae_p-be_q)\le(a+b)M\eta\). Thus \(G/((a+b)M)\) lower-bounds uniform reverse deficiency when \(a+b>0\). At \(a+b=0\), the rows supply the zero bound. The argument admits stochastic recoveries that move mass across fibers and also applies to real-valued laws.

[Lean](../../../lean4/BoundedLoss.lean) checks the signed residual estimate, the contraction inequality with an added residual, and the two-parameter bound after clearing the recovery denominator. [Rust](../../../code/rust/src/deficiency_lp/compression.rs) computes the two positive masses and the exact rational bound using the original experiment and the report map. It also accepts the parameter pair and report returned by the [exact recovery test](../report_sufficiency/README.md).

The [fixtures](../../../code/rust/tests/task_compression.rs) compare each failed conditional-law check in the 100-pair test set against the exact reverse LP. Two merged point masses attain the bound \(1/2\). With three merged points, the same pair certificate gives \(1/2\) while uniform deficiency is \(2/3\). [Archived comparison plan](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/evidence/embedded_limits/extension_plan.md#3-extend-paper-001s-solver-to-experiment-comparison).

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test task_compression`.
