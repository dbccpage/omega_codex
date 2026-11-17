# Finite-stream seed product under heterogeneous staleness

The [archived Q.4(c) proof](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (line 145) counts joint reports via the possible values in each component. The active proof works for any finite list of streams and uses the values actually present in each seed interval.

Index observations from zero. A seed of length \(T\) supplies the palette \(P_a=\{R_a(s):0\le s<T\}\) for each stream \(a\). At every later observation \(t\) through the end of the checked prefix, each stream has an earlier tested source \(s_a(t)<t\) that agrees with its current report. The sources may vary across streams and ticks. With positive staleness \(\ell_a(t)\le T\), complete coverage, available views, and successful comparisons, one can take \(s_a(t)=t-\ell_a(t)\).

Every chain of earlier sources terminates in the seed interval. Agreement along that chain gives \(R_a(t)\in P_a\). Hence each joint report belongs to \(\prod_a P_a\). Let \(m_a=|P_a|\) and let \(N_a\) be the size of a local carrier covering the seed values. If a prefix has \(K+1\) observations with no repeated joint report, then
\[
K+1 \le \prod_a m_a \le \prod_a\min(T,N_a).
\]
A strictly improving chain under a fixed transitive irreflexive report-grounded order supplies the no-repetition premise. The product bounds the size of the prefix. A particular schedule may visit only some of the Cartesian combinations.

Lean removes duplicates in each seed list and counts a Cartesian enumeration. The proof uses the existing seed ancestry theorem to embed the prefix into that enumeration. The carrier corollary bounds each factor separately. The empty list of streams has one possible tuple, and any empty component palette gives a zero product.

Rust validates one earlier matching source per stream and checked post-seed tick. It retains the seed origins, multiplies the exact counts with arbitrary-precision integers, and returns the first repeated joint report, if present. It checks earlier-copy agreement directly. The maximum age premise is needed only when deriving the earlier-copy witnesses from a bounded-staleness protocol.

The three-stream fixture uses a constant stream, an alternating binary stream and a three-value periodic stream. Its first three observations yield counts \(1,2,3\). All six joint reports occur before the first repeat, at tick \(6\), using post-seed comparison ages at most three. A separate fixture computes \(2^{128}\) for 128 two-value seed palettes from two observations.

[Lean](../../../lean4/LatencyEndpoints.lean) · [Seed ancestry and heterogeneous counterexample](../latency_detection_deadline/README.md) · [Rust replay](../../../code/rust/src/latency_endpoints.rs) · [Rust fixtures](../../../code/rust/tests/latency_endpoints.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
