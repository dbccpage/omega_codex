# Parity and exact gluing defect of the archived 18-ray table

Two archived drafts give the same nine bases in different orders. The [earlier draft](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_004952_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 73–89) and the [later draft](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 73–105) use different one-mismatch witnesses. The evidence here concerns these archived tables. The earlier rows correspond to later rows \(1,2,4,6,3,8,5,7,9\).

All 18 distinct ray representatives have sign coordinates and first nonzero entry \(+1\). There are four nonzero mutually orthogonal vectors in each listed basis. Each ray occurs in two distinct bases. Sorting incidences by context or by ray yields the same incidence list up to permutation. No triple of contexts shares a ray. Each context has degree four in the resulting simple graph, where every ray gives one edge.

Suppose the local support consists of assignments selecting exactly one ray per context. A selection at the two endpoints of the same ray is mutual. Let \(m\) count mutual rays and \(x\) count rays selected at exactly one endpoint. Counting selections by context and by ray gives
\[
9=2m+x .
\]
The defect \(x\) is odd, so it is at least one. A global assignment would make both endpoints agree for every ray, which would give zero. The lower bound holds for any restriction of the local choices to one-click assignments.

For attainment in the later draft, select the matching rays \(0001,1001,0011,0101\) in both of their contexts. This covers the first eight bases. The ninth chooses \(0110\), which differs from its other endpoint in the eighth basis. All other overlaps agree. In the earlier draft, the four listed matching rays cover contexts \(1\) through \(8\) under its own row order. Its ninth basis chooses \(1\bar111\), the only mismatching ray in that witness. Both witnesses attain defect one in the declared family of one-click choices. If specific local support restricts which clicks have positive probability, attaining this upper bound requires that an attaining witness be available in that support.

Lean checks the incidence permutation, basis geometry, the double count, the parity obstruction, and both attaining selections. Rust checks all 54 within-basis inner products and exhaustively replays the \(4^9=262{,}144\) local selections. It also verifies both named matchings and rejects malformed incidence or invalid choices. A promotion rule that requires an actual common section then refuses under the declared support.

[Lean proof](../../../lean4/OneClickGluing.lean) · [Rust comparison checker](../../../code/rust/src/one_click_gluing.rs) · [Archived fixtures](../../../code/rust/tests/one_click_gluing.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
