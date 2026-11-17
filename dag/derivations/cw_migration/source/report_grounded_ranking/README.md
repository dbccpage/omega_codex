# Strict ranking by reports

The RSI monograph conditions strict dominance on report grounding in Definition 3.3 and uses this premise in Lemma 1c. Let \(q:S\to R\) be the specified report map and \(\succ\) a transitive, irreflexive relation on \(S\). Grounding means that one can replace either state in a true comparison by another state with the same report. [RSI monograph](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/docs/pre_integration_monograph.md), [archived Lean proof](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/RelationalRsiNoGo.lean#L249)

If a finite trajectory satisfies \(s_{i+1}\succ s_i\) at every step, transitivity gives \(s_j\succ s_i\) for every \(i<j\). When \(q(s_j)=q(s_i)\), grounding would transfer this comparison to \(s_i\succ s_i\). Irreflexivity rules it out.

Conversely, if the reported values of a finite trace are distinct, define \(\rho(q(s_i))=i\). This is well-defined on the observed reports. It gives a strict numerical ordering grounded in the report map and satisfying every step in the trace. Thus

\[
\bigl(\exists \rho:R\to\mathbb{N},\ \forall i+1<n,\ \rho(q(s_i))<\rho(q(s_{i+1}))\bigr)
\quad\Longleftrightarrow\quad
\operatorname{Nodup}[q(s_0),\ldots,q(s_{n-1})].
\]

The total Lean rank uses the first occurrence index and assigns \(n\) to reports outside the trace. This is an existence result for a rank fitted to the supplied trace. Preservation of any separately specified ordering beyond that trace needs its own argument. If the reports are covered by a finite list of length \(N\), a duplicate-free trace has at most \(N\) observations. A nonempty trace can therefore have at most \(N-1\) strict transitions. The [first-trigger derivation](../joint_report_stopping/README.md) treats the case where the run also has an explicit rule for stopping at a repeat.

[Lean](../../../lean4/ReportGroundedRanking.lean) proves collision exclusion, transitive propagation, the ranking equivalence, and the carrier bound. [Rust](../../../code/rust/src/report_grounded_ranking.rs) returns the positional rank on occupied reports or two different indices carrying the same report. It can independently check a supplied ranking or collision. The [tests](../../../code/rust/tests/report_grounded_ranking.rs) compare with all 27 assignments of ranks in \(\{0,1,2\}\) to a three-report alphabet on 121 traces of lengths zero through four. They also check rejection of missing ranks, ties, and invalid collision witnesses.

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
