# Exact recovery after deterministic reporting

Let \(c:X\to Y\) be a surjection of nonempty finite alphabets. For fine observation laws \(p_\theta(x)\), put \(F_y=c^{-1}(y)\) and \(q_\theta(y)=\sum_{x\in F_y}p_\theta(x)\). A single stochastic kernel recovers every fine row from its report row exactly if and only if, for each \(x\in F_y\) and pair of parameters \(\theta,\phi\),

\[
p_\theta(x)q_\phi(y)=p_\phi(x)q_\theta(y).
\]

For necessity, fix a report \(y\) and take the signed row \(d=q_\phi(y)p_\theta-q_\theta(y)p_\phi\). Its sum on \(F_y\) is zero. Any nonzero entry on that fiber produces strict cancellation when pooled, using \(d\) or \(-d\) so the chosen entry is positive. Pooling cannot increase positive mass on any other fiber. A recovery kernel for both parameter rows would recover the signed row by linearity. Its contraction of positive mass would force equality after pooling, contradicting strict cancellation. This argument permits recovery rows that send mass across fibers.

For sufficiency, choose a reference parameter \(\phi\) with \(q_\phi(y)>0\) for every report that occurs under some parameter. Put \(k_y(x)=p_\phi(x)/q_\phi(y)\) for \(x\in F_y\), with zero elsewhere. The row sums to one, and the displayed equation gives \(q_\theta(y)k_y(x)=p_\theta(x)\). If no parameter gives positive mass to a report, put a point mass at any member of its fiber. That row contributes zero to every replay.

The written argument applies to real-valued laws. [Lean](../../../lean4/BoundedLoss.lean) checks the necessity theorem in integer numerator units with a supplied partition identity, the contraction and strictness steps, and the sufficient coordinate equation after clearing denominators. The row construction above proves sufficiency over the partition.

[Rust](../../../code/rust/src/deficiency_lp/compression.rs) checks common positive experiment mass and the equations against one reference per report. Failure returns the report, both parameter indices, and a fine observation where the equation fails. Success builds a common-denominator kernel, reducing the individual rows before taking their least common multiple. The [fixtures](../../../code/rust/tests/task_compression.rs) verify exact replay and agreement with the optimum of the reverse LP for 100 experiment pairs. They also check unseen reports, large integer masses, and malformed input. [Archived comparison plan](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/evidence/embedded_limits/extension_plan.md#3-extend-paper-001s-solver-to-experiment-comparison).

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test task_compression`.
