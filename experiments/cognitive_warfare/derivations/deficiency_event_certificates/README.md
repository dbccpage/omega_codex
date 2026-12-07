# Deficiency certificates from weighted events

Fix a finite parameter list and two finite experiments \(p_{\theta i}\) and \(q_{\theta j}\) with equal source and target mass at each \(\theta\). Give each parameter an event indicator \(a_{\theta j}\in\{0,1\}\) and an integer weight \(w_\theta\ge0\) with \(W=\sum_\theta w_\theta>0\). Define the scores

\[
c_{ij}=\sum_\theta w_\theta p_{\theta i}a_{\theta j},
\qquad
R=\sum_\theta w_\theta\sum_j q_{\theta j}a_{\theta j}.
\]

Choose any cap \(b_i\ge c_{ij}\) for every output \(j\). For a kernel \(K\) with row sums one and nonnegative entries, the weighted simulated event mass is \(\sum_{ij}K_{ij}c_{ij}\le\sum_i b_i\). If \(\eta\) uniformly bounds the total-variation error, each event deficit is at most \(\eta\). Multiplying by the weights and summing gives

\[
\eta\ge \frac{R-\sum_i b_i}{W}.
\]

The proof uses sums, products, and order, and the same written inequality applies to real kernels. [Lean](../../../lean4/BoundedLoss.lean) checks the exact integer statement \(D(R-\sum_i b_i)\le W\epsilon\) for kernel denominator \(D>0\) and maximum error \(\epsilon\) in simulated numerator units. If a specific kernel attains equality, cross-multiplication shows that every candidate with its own denominator has at least the same error. For inputs representing probabilities at a common mass scale, divide the certified error in mass units by that scale.

For binary erasure both source rows are the point mass on a single input. The target rows concentrate on different outputs. Select each target point as its event and give each weight one. Then \(R=2\), the only source cap is one, and \(W=2\). The fair coin attains the lower bound \(1/2\). Lean checks both the bound for arbitrary nonnegative integer row numerators and the fair coin's error for each parameter.

The [Rust verifier](../../../code/rust/src/bounded_loss.rs) checks supplied source and target vectors, the candidate kernel, and the shared error against every parameter. It derives the caps as the maximum scored output of each row and requires an exact match to the claimed upper bound. The finite fixtures check identity and a noisy exact garbling, 560 binary erasure kernels through denominator 32, and mutations of the weights, events, and claimed error. [Tests](../../../code/rust/tests/deficiency.rs).

This verifier accepts supplied certificates in the one-event-per-parameter class. Existence of witnesses in this class for arbitrary experiment pairs remains open. The [finite deficiency solver](../deficiency_simplex/README.md) generates general LP witnesses within its resource limits, and the [decision witness](../deficiency_decision/README.md) uses bounded payoffs extracted from those witnesses. [Archived comparison plan](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/evidence/embedded_limits/extension_plan.md#3-extend-paper-001s-solver-to-experiment-comparison).

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test deficiency`.
