# Reduced recovery LP for uniform supports under complete erasure

Let the constant report erase the fine observation. Each parameter has a uniform law \(p_t\) on a support \(S_t\) of the same size \(k>0\) in an alphabet of size \(n\ge k\). A recovery is a single probability law \(q\) on this alphabet. Its row error in half-\(L^1\) units is

\[
\operatorname{TV}(q,p_t)=1-\sum_{x\in S_t}\min(q_x,1/k).
\]

This follows from \(z-(z-a)_+=\min(z,a)\) and \(\sum_xq_x=1\). Cap each coordinate at \(1/k\), giving \(b_x=\min(q_x,1/k)\). The mass removed is \(d=1-\sum_x b_x\), and the total headroom is \(H=\sum_x(1/k-b_x)=n/k-1+d\ge d\). When \(H>0\), refill proportionally to headroom:

\[
q'_x=b_x+(1/k-b_x)d/H.
\]

If \(H=0\), then \(d=0\) and \(q'=b\). In both cases the new law has total mass one, stays between zero and \(1/k\), and has \(q'_x\ge b_x\). Consequently its overlap with every support is at least the original overlap. There is an optimal capped law because the finite simplex is compact and the objective is continuous.

For capped laws write \(u_x=kq_x\), \(h=k\epsilon\). The exact uniform recovery problem is

\[
\min h,\qquad
0\le u_x\le1,\qquad \sum_x u_x=k,\qquad
\sum_{x\in S_t}u_x+h\ge k\quad(\text{every }t),\qquad h\ge0.
\]

The optimum recovery error is \(h/k\). The cap-and-refill argument covers arbitrary recovery laws, while every feasible point gives a law with row error at most \(h/k\). This extends [balanced erasure](../balanced_erasure_recovery/README.md) to support families with no supplied balancing prior.

For the supports \(\{0,1\},\{0,2\},\{0,3\}\), the law \((1/2,1/6,1/6,1/6)\) has error \(1/3\). Summing the three capped row constraints gives \(2+2u_0+3h\ge6\), and \(u_0\le1\) forces \(h\ge2/3\). Uniform recovery has error \(1/2\).

[Lean](../../../lean4/BoundedLoss.lean) checks the coordinate overlap identity, the refill cap and mass equality in scaled units, monotonicity of overlap on each support, and the capped residual formula. The real-valued reduction is given above.

[Rust](../../../code/rust/src/deficiency_lp/support_erasure.rs) builds the reduced LP with \(2n+m+1\) columns and \(n+m+1\) equalities for \(m\) parameter rows, including slack variables. The existing exact simplex solves it and the shared standard-form verifier checks primal feasibility, dual feasibility, and objective equality. The result is replayed against the original row variations. A nonconstant report or a valid family outside the uniform-support hypotheses yields an empty result.

The [tests](../../../code/rust/tests/task_compression.rs) compare the optimum to the full, separately formulated deficiency LP for all 63 nonempty families of two-point supports on four observations. They check the overlapping example, malformed applicability, and tableau and pivot limits. On the overlapping example the reduced formulation uses 189 tableau cells, and the general formulation exceeds that limit.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test task_compression --test deficiency_simplex`.
