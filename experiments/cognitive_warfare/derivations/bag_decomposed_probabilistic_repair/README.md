# Exact repair on a supplied decomposition into bags

The archived objective measures entrywise \(L_1\) distance from observed context tables to marginals of a joint law. Let \(C_i\) be the observed scopes, \(P_i\) their laws, and \(c_i\ge0\) their weights. Unit weights recover the archived objective. [Archived objective, line 67](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

Supply a running-intersection forest on bags \(B_j\) and a host \(h(i)\) with \(C_i\subseteq B_{h(i)}\) for every observation. Feasible bag tables \(Q_j\) are normalized, nonnegative, and agree exactly on every parent separator. A candidate joint law projects to feasible bag tables. Conversely, gluing a feasible bag family produces a joint law \(J\) with \(J|_{B_j}=Q_j\). Restricting once more gives \(J|_{C_i}=Q_{h(i)}|_{C_i}\), so costs agree term by term:
\[
\sum_i c_i\|J|_{C_i}-P_i\|_1
=\sum_i c_i\|Q_{h(i)}|_{C_i}-P_i\|_1 .
\]
The two directions show that every rational budget is feasible for joint repair exactly when it is feasible for the bag LP. Observations can repeat or overlap, and a bag may host several observations or none. The running-intersection condition belongs to the bags.

The solver uses a variable for every bag word and two absolute-deviation rows for every observed context cell. Each prediction is the sum of the assigned bag variables that project to that cell. For \(B\) total bag cells and \(L\) total observed cells, it uses \(B+3L+1\) original columns. There is one normalization row per bag and one separator row per shared outcome except the final cell, which is redundant by normalization. These sizes depend on the supplied decomposition and remain exponential in the largest bag's scope size at fixed alphabet size greater than one. The solver validates the supplied decomposition and replays the exact primal-dual certificate before gluing the bag law.

For the four CHSH contexts \(\{A_x,B_y\}\), the two bags \(\{A_0,B_0,B_1\}\), \(\{A_1,B_0,B_1\}\) share \(\{B_0,B_1\}\). Each context is scored on its Alice-setting bag. Rust checks both archived optima \(4/5\) and \(94/125\) against the full exact LP, then enumerates the four covered measurements to replay the reconstructed marginals. The bag queries run with 130 ambient measurements. Separate fixtures check repeated weighted observations and reject missing, out-of-range, and noncontaining bag assignments.

[Lean proof](../../../lean4/WeightedProfileDefect.lean) · [Rust implementation](../../../code/rust/src/deficiency_lp/probabilistic_gluing/forest_repair.rs) · [Rust tests](../../../code/rust/tests/probabilistic_gluing.rs) · [Local forest LP](../running_intersection_local_repair/README.md) · [Archived CHSH repair](../rational_chsh_gluing/README.md)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test probabilistic_gluing
~~~
