# Weighted indicator and profile defects

The [archived overlap model](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 129–131) allows a mismatch indicator or the \(\ell_1\) distance between endpoint profiles. Both are summed over the required directed comparison occurrences. Give each occurrence \(p=(a,b)\) a nonnegative rational weight \(w_p\).

For labels \(r\) and a fixed palette of rational profiles \(v_i\in\mathbb Q^d\), the two costs are
\[
D_{\rm ind}(r)=\sum_{p=(a,b)} w_p\,\mathbf 1[r_a\ne r_b],
\qquad
D_1(r)=\sum_{p=(a,b)}w_p\sum_{j<d}\lvert v_{r_a,j}-v_{r_b,j}\rvert .
\]
For the archived unweighted formulas use \(w_p=1\) on every occurrence. The general weighted costs are zero exactly when every positively weighted term has agreeing endpoints in the relevant sense. For the profile cost, agreement is coordinatewise equality. A zero weight allows a required mismatch at zero cost. The Rust profile palette requires equal widths and distinct profile values, so each label represents one profile.

For a palette of two profiles, every mismatching pair has the same \(\ell_1\) separation. In that case profile defect is a constant multiple of the weighted indicator defect. With more profiles, the cost may depend on which distinct labels are assigned. A match at cost zero remains compatible with a separate requirement to verify packet delivery.

The Rust solver contracts the hard equalities, checks the hard mismatch graph for an initial feasible assignment, and searches for an assignment of smaller total cost. Each required occurrence contributes once, when the second endpoint component is assigned. The partial cost is a lower bound on every extension because all remaining contributions are nonnegative. The solver can discard a partial assignment once its cost is at least the best complete cost. In profile mode the search keeps the identity of every palette entry, since its coordinates determine distances. The search is exact and can take exponential time.

The fixtures compare the weighted profile minimum with exhaustive labelings of all 729 four-slot evidence patterns for palette sizes zero through four. They also check fractional costs, multidimensional profiles, zero weights, and rejection of malformed data. The archived weighted-distance option applies to defined endpoint profiles. Certification under the declared gate still requires any specified delivery and improvement evidence.

[Lean proof](../../../lean4/WeightedProfileDefect.lean) · [Unit joint defect](../joint_comparison_defect/README.md) · [Rust solver](../../../code/rust/src/latency_endpoints.rs) · [Rust fixtures](../../../code/rust/tests/latency_endpoints.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
