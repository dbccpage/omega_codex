# Deterministic gluing under running intersection

The archived contextuality draft defines restrictions of local sections to context intersections and asks whether one global assignment has a supported restriction on each context. The order and support-transfer hypothesis below give a sufficient condition for that assignment. [Archived support and gluing definitions, lines 36–41 and 65](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

Let \(C_1,\ldots,C_n\) be ordered scopes with local supports \(S_1,\ldots,S_n\). Write \(U_{i-1}=\bigcup_{j<i}C_j\). Each root has \(C_i\cap U_{i-1}=\varnothing\) and \(S_i\ne\varnothing\). Every other scope has a designated parent \(p(i)<i\) such that
\[
C_i\cap U_{i-1}\subseteq C_{p(i)},\qquad
\pi_{I_i}S_{p(i)}\subseteq\pi_{I_i}S_i,\qquad I_i=C_i\cap C_{p(i)}.
\]
The first inclusion gives \(C_i\cap U_{i-1}=I_i\). Equal support projections along parent edges imply the second inclusion. Directional transfer suffices and permits extra child projections.

Suppose \(g\) on \(U_{i-1}\) has a supported restriction on each earlier scope. At a root choose any supported row. At a child, \(g|_{C_{p(i)}}\) lies in the parent support, so the projection inclusion supplies a row of \(S_i\) extending \(g|_{I_i}\). Keep \(g\) on earlier measurements and use the new row on \(C_i\setminus U_{i-1}\). The equality of intersections guarantees that every earlier restriction is preserved. Induction from the empty prefix produces a supported assignment on the entire union. The deterministic gluing minimum is therefore zero.

For the triangle of scopes \(\{0,1\},\{1,2\},\{2,0\}\), the last scope shares one measurement with each of the earlier scopes and neither contains both. Equality on the first two scopes and inequality on the third give matching singleton projections and force positive defect. Conversely, a failed transfer may still allow a global solution. For instance, \(S_1=\{0,1\}\) on \(\{0\}\) and \(S_2=\{(0,0)\}\) on \(\{0,1\}\) admit a joint assignment even though the parent row \(1\) cannot transfer.

Lean checks the prefix extension, parent step, forest induction, and zero-minimum consequence. Rust validates the supplied parent order and checks every parent row using an index of child projections. It returns the selected row indices and glued assignment without enumerating the product of supports. The tests compare the certificate decision with independent projection checks on all 4,096 binary chain supports, compare accepted fixtures with the exhaustive minimum, and check a branching example, disconnected roots, invalid certificates, and the triangle obstruction. The result concerns supported assignments and makes no assertion about reproducing prescribed probability weights.

[Lean proof](../../../lean4/FiniteSupportGluing.lean) · [Rust implementation](../../../code/rust/src/finite_support_gluing.rs) · [Rust tests](../../../code/rust/tests/finite_support_gluing.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test finite_support_gluing
~~~
