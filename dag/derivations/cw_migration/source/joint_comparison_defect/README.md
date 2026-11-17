# Minimum joint comparison defect

The [archived declared defect](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_004952_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 111–113) sums the mismatch indicators of the two directed views on every required edge. View occurrences are listed explicitly. Let \(P\) be that list of identified endpoint pairs, and let \(r\) be a report assignment satisfying the hard comparison evidence. Its unit mismatch defect is
\[
D_P(r)=\sum_{(a,b)\in P}\mathbf 1[r_a\ne r_b].
\]
Each occurrence contributes separately. The hard evidence can contain both equalities and inequalities.

There is an assignment with \(D_P(r)=0\) exactly when the hard evidence together with equality for every required pair admits a single model. For a finite alphabet, contract all those equalities and apply the [quotient coloring criterion](../finite_comparison_alphabet/README.md). A separate model for each required pair can give a different answer.

More generally, a defect at most \(b\) is feasible exactly when some choice of at most \(b\) required occurrences can be waived so that every retained comparison agrees in a single model. From a feasible assignment, waive exactly the mismatching occurrences. Conversely, a model of the retained equalities has mismatches only among the waived occurrences, so its defect is bounded by the number waived. This equivalence counts occurrences even if the same pair appears repeatedly.

For a binary example, require \(r_0\ne r_2\) as hard evidence and include \((0,1)\) and \((1,2)\) as the two soft comparison requirements. Each soft equality can hold separately. Both together would give \(r_0=r_2\). In every compatible binary assignment, exactly one soft comparison mismatches. This supplies a positive minimum even though no individual soft pair is forced to mismatch.

The Rust minimizer first seeks a model of the hard evidence and uses its mismatch count as an upper bound. It searches waiver sizes in increasing order below that bound. For each size, it enumerates the subsets of that many required occurrences, contracts the retained equalities, and checks finite colorability. The first feasible size gives a global minimum. If no smaller size is feasible, the initial model attains the minimum. The return value lists the actual mismatch indices of a minimizing model. Subset search and coloring may both take exponential time.

The fixtures compare the minimum to exhaustive assignments for all 729 four-slot evidence patterns at palette sizes zero through four. They also check a repeated-probe variant of the binary example. A zero-defect completion certifies compatibility with the comparison evidence. To certify a step under the archived promotion rule, the required delivered views and strict grounded improvement must also be established.

[Lean proof](../../../lean4/LatencyEndpoints.lean) · [Declared coverage](../declared_coverage_audit/README.md) · [Rust minimizer](../../../code/rust/src/latency_endpoints.rs) · [Rust fixtures](../../../code/rust/tests/latency_endpoints.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
