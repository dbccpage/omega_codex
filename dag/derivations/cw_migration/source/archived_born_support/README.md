# State-dependent Born support on the archived 18-ray table

The archived arguments correctly require one click per basis. Full support is a separate hypothesis. The pure state aligned with ray \(0010\) permits only that click in the first basis. The result below shows why the minimum of one survives this and every other Born support on the archived geometry. [Earlier draft, lines 73–91](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_004952_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md). [Later draft, lines 73–105](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

## The rank condition for a Born support

Let \(r\) be the nonzero sign representative of a ray and \(P_r=rr^\dagger/(r^\dagger r)\) its rank-one projector. With a nonzero positive semidefinite operator \(\rho=S^\dagger S\), the Born weight is
\[
\operatorname{tr}(\rho P_r)=\frac{\lVert Sr\rVert^2}{r^\dagger r}.
\]
Positive normalization of \(\rho\) does not affect support. A forbidden ray therefore lies in the proper subspace \(\ker S\). In particular no four linearly independent archived rays can all be forbidden. The determinant test uses the archived integer vectors. A nonzero integer determinant remains nonzero over \(\mathbb C\), so this argument covers arbitrary complex pure and mixed states for the declared projective bases. The two occurrences of a ray use the same projector and therefore have the same support bit.

Lean proves the combinatorial result for any Boolean support satisfying this rank condition. It also proves that four independent rays cannot annihilate a nonzero rational four-vector. Applying this to the real and imaginary parts gives a checked Gaussian-rational specialization. For a finite list of nonnegative rank-one components, Lean identifies positive Born numerators with the union of the supports of the positively weighted components. An effective nonzero component supplies the rank condition. The general complex claim uses the written operator factorization above.

## Five matching witnesses

Using zero-based ray IDs in first-appearance order in the later table, the five matchings are
\[
(3,4,10,16),\quad(2,5,8,12),\quad(1,7,13,14),\quad(0,6,9,15),\quad(3,4,11,17).
\]
Lean checks that each is a four-edge matching. If all five were blocked, choose one forbidden ray in each. The resulting \(4^5=1{,}024\) possible transversals each contain four rows of nonzero determinant. Hence at least one matching survives. Every basis independently contains four spanning rays, so every context has a permissible fallback. The feasible one-click optimum is then \(9-2(4)=1\), by [the matching formula](../one_click_matching/README.md). The odd count excludes perfect agreement.

The previous combinatorial example with defect three forbids rays \(9,10,12,14\). These four already span the four-dimensional space. Its support cannot arise from a nonzero positive state on these projectors.

Rust computes exact support and a minimum-defect assignment from Gaussian-rational vectors and nonnegative rank-one weights. Its independent regression suite forms normal vectors from triples of archived rays and finds 96 distinct forbidden-ray masks from the resulting hyperplanes. All 96 admit a four-edge matching. The tests also cover a sparse basis state, a mixed complex example, and invalid weights.

[Lean proof](../../../lean4/OneClickGluing.lean) · [Rust implementation](../../../code/rust/src/archived_born_support.rs) · [Rust tests](../../../code/rust/tests/archived_born_support.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test archived_born_support
~~~
