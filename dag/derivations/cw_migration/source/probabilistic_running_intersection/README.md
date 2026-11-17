# Probabilistic gluing under running intersection

The archived empirical model requires local probability tables to agree on shared measurements. It defines a positive joint extension by exact reproduction of every local table. [Archived definitions, lines 36–41](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

Let \(P_i\) be normalized nonnegative rational laws on scopes \(C_i\), ordered with parents before children. Let \(U_{i-1}=\bigcup_{j<i}C_j\). A root is disjoint from \(U_{i-1}\). For a child, require \(C_i\cap U_{i-1}=C_i\cap C_{p(i)}=I_i\). A joint law implies that \(P_i\) and \(P_{p(i)}\) have the same marginal \(m_i\) on \(I_i\), since both marginals come from the joint law by restriction. The converse holds on the declared order.

Suppose \(Q\) already realizes the earlier laws on \(U_{i-1}\). Its restriction to \(I_i\) has the parent law's marginal \(m_i\) because \(I_i\subseteq C_{p(i)}\). For a compatible earlier word \(a\) and child word \(b\), couple their weights by
\[
W(a,b)=
\begin{cases}
Q(a)P_i(b)/m_i(s), & a|_{I_i}=b|_{I_i}=s,\ m_i(s)>0,\\
0,&\text{otherwise}.
\end{cases}
\]
On a positive fiber, summing over compatible child words cancels \(m_i(s)\) and recovers \(Q(a)\). Summing over the earlier words recovers \(P_i(b)\) by the same argument. On a zero fiber every summand in each nonnegative marginal is zero. The zero convention therefore preserves both laws. The coupling is nonnegative and has total mass one. Overlay the agreeing words on the union of the scopes. This keeps the earlier word on \(U_{i-1}\) and gives the child word on \(C_i\), so all previous marginals and the new one are preserved. At a root the separator is empty and its only cell has mass one. Induction from the empty word gives the joint law.

Lean works with finite lists of weighted atoms. It checks the equivalence between equality of projected cell masses and equality of all projected expectations, the two marginals of the coupling, normalization, the necessity of agreement, and the construction on an arbitrary certified order. Rust checks the same separator masses in the child's measurement order, then stores the root tables and conditional factors \(P_i(b)/m_i(b|_{I_i})\). The mass of a global word is their product, with absent measurements fixed to outcome zero. Construction visits local and separator tables without enumerating global words.

A separator mismatch excludes a joint law even if all local supports glue. A rejected parent order leaves joint feasibility undecided. On the three-context cycle with two equality laws and one inequality law, all singleton marginals agree but no assignment satisfies all three support conditions, so there is no joint extension. The running-intersection hypothesis prevents that cycle from being used as a certificate.

The Rust tests replay every marginal of a sparse ternary branching example with reordered two-coordinate separators, zero-mass cells, and a disjoint root. A 130-measurement chain verifies exact atom lookup without a machine-sized global table. A mismatched binary separator is also checked against the general exact repair LP.

[Lean proof](../../../lean4/WeightedProfileDefect.lean) · [Rust implementation](../../../code/rust/src/deficiency_lp/probabilistic_gluing/running_intersection.rs) · [Rust tests](../../../code/rust/tests/probabilistic_gluing.rs) · [General repair LP](../probabilistic_gluing/README.md)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test probabilistic_gluing
~~~
