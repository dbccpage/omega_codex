# Fermion Sign on Finite Graphs

**AuthorityEffect:** None.

Read the combined [manuscript](paper.md), the [claim ledger](paper_claim_ledger.md), and the [edition history](paper_change_log.md). The source manuscripts are Parts I–VII of `paper.md`. Parts VI and VII are the meron benchmark and the Hubbard paper. The 21 October 2026 audit in the claim ledger is the current disposition where it is lower than a source label.

## Directory Index and Live Replay Pointers

- [paper.md](paper.md) — Parts I–VII: the monograph, the SQL reading, the finite-graph manuscript, the long problem manuscript, the derivation inventory, the meron benchmark, and the Hubbard paper.
- [code/sign_sql](code/sign_sql) — exact models plus the Hubbard model, schema, and reproducibility tests.
- [lean4](lean4) — finite-sign modules plus the meron census files.
- [docs](docs) — fermion-sign notes plus the meron records.
- [Claim ledger](paper_claim_ledger.md) — the 2 October rows, including `INV-INVOL-CANC`, `INV-DISJOINT-SPEC`, and `INV-PHYS-FENCE`, plus `FSP-SWITCHING-NORMAL-FORM` and `FSP-EFFICIENT-SAMPLING-OBLIGATIONS`.
- [`lean4/FermionSignAll.lean`](lean4/FermionSignAll.lean) — existing finite-graph sign module.
- [`lean4/ContainerlessSignPushforward.lean`](lean4/ContainerlessSignPushforward.lean) — Core Lean 4.33.0 containerless pushforward, odd-cycle contact, and Schur-complement lower-bound theorems (zero Mathlib, zero `sorry`, zero `native_decide`).
- [docs/fsp_centralization_dossier.md](docs/fsp_centralization_dossier.md) — 26 December 2026 repo-wide FSP centralization dossier: source-to-target disposition map, deduplicated idea registry, conflicts and broken references (Phases 1–3 of the centralization pass).
- Corrected external pointer (not a replay target): `src/review/magic_gap.rs` — Tier 0 review-area Rust (PyO3, not workspace-built) implementing the Z2 worldline frustration builders and the stabilizer-entropy magic-gap functions behind the 26 December 2026 addendum prepared for [paper.md](paper.md) (see the dossier, §4). Bravyi–Kitaev is not implemented there.
- Scoped Rust CAR Jordan–Wigner replay: `cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p tfqm_fsp --test jordan_wigner_hop_sign` ([`jordan_wigner_hop_sign.rs`](../../../../code/rust/sciences/physics/quantum_physics/fermion_sign_problem/tests/jordan_wigner_hop_sign.rs)).
- Exact rational and integer witness replay: `python3 -B experiments/009_encryption/code/tests/containerless_frontier_checks.py` ([`containerless_frontier_checks.py`](../../../../experiments/009_encryption/code/tests/containerless_frontier_checks.py)).

## Signed Pushforwards Versus Positive Support (DER-44992)

**Statement** Under a boundary quotient or fiber pushforward $q_* w$, nonnegative `Nat` weights (`ZeroSumFree`, total weight $Z_{\text{abs}}$) vanish if and only if every weight in the fiber is zero, whereas signed `Int` weights cancel identically (`intFiberSum [1, -1] = 0`) while retaining positive total mass (`natFiberSum [1, 1] = 2`).

**Holds On (Terms)** Finite weight lists over `Nat` (additive monoid without cancellation) and `Int` (`nat_pushforward_zero_iff_all_zero`, `int_pushforward_cancels_nonzero`).

**Discharges / Extends** Formalizes the `DER-44992` pushforward split separating positive classical support from signed fermionic interference inside [paper.md](paper.md#part-iii-the-fermion-sign-on-finite-graphs) and links directly to [TFQM §9.4](../010_theory_of_finite_quantum_mechanics/paper.md#94-containerless-frontier-factoring-majorana-readouts-fermion-signs-and-absolute-limits) and [rsabreak](../../../../experiments/009_encryption/paper.md#containerless-pushforward-hierarchy-and-witness-limits).

**Counterexamples / Excluded Scope** countermodel: the signed fiber `[1, -1]` sums to `0` while every entry is nonzero and its unsigned mass is `2`. obstructs: inferring triviality of a fiber from a zero signed pushforward, or lifting an involution cancellation (`INV-INVOL-CANC`) without checking observable numerators.

**Lean / Rust / Receipt Pointers** [`nat_pushforward_zero_iff_all_zero`, `int_pushforward_cancels_nonzero`](lean4/ContainerlessSignPushforward.lean) · [`jordan_wigner_hop_sign.rs`](../../../../code/rust/sciences/physics/quantum_physics/fermion_sign_problem/tests/jordan_wigner_hop_sign.rs).

## Non-Bipartite Hubbard Contacts, Continuum Coulomb QMA-Hardness, and Absolute Limits

**Statement** Replacing one ferromagnetic two-hop Heisenberg contact link ($J_e < 0$) around a square plaquette by an antiferromagnetic three-hop link ($J_e > 0$) produces a 9-cycle contact graph that admits no 2-coloring (in contrast to the 2-colorable 8-cycle control), escaping bipartite sign protection; moreover, trial subspace projection supplies a variational upper bound on the lowest eigenvalue. With complementary block $c>0$ the exact Schur-complement square-completion lower bound $(ca - \beta^2)p^2 \le c(ap^2 + 2\beta pq + cq^2)$ controls the first-coordinate mass $p^2$. A normalized bound at level $\lambda$ needs a bound on the shifted form $H-\lambda I$. Full spinful continuum Coulomb ground-state approximation with binary or unit nuclear charges is QMA-hard with unit promise gap $b - a \ge 1$.

**Holds On (Terms)** Finite graph 2-colorability (`Fin 9` vs `Fin 8`), integer quadratic forms with complement coefficient $c > 0$, and—as an external Supplied theorem—clamped-nuclei spinful continuum Coulomb Hamiltonians $\bigwedge^N L^2(\mathbb{R}^3; \mathbb{C}^2)$ with binary ([275-01.pdf](../../../../experiments/external_papers/openai_math_review/papers/275-01.pdf) Theorem 1.1) or unit ($Z_\alpha = 1$, [275-02.pdf](../../../../experiments/external_papers/openai_math_review/papers/275-02.pdf) Theorem 1) nuclear charges and omitted nuclear repulsion.

**Discharges / Extends** Mechanizes the combinatorial odd-cycle contact obstruction (§2.3 of `275-01`) and exact algebraic square-completion step of continuum complement elimination (`275-01` Lemma 5.4; `275-02` Prop. 5), setting the absolute complexity boundary above finite-graph sign identities.

**Counterexamples / Excluded Scope** countermodel: `H = [[1, 2], [2, 1]]` has projected Rayleigh quotient `1 > 0` on the first coordinate yet attains `u^T H u = -2 < 2 = 1 * ||u||^2` at `u = (1, -1)` although the unshifted complementary block is positive (it equals 1, the proposed spectral level) (`projected_lower_bound_fails_without_complement_gap`), and $H=\left(\begin{smallmatrix}1&2\\2&5\end{smallmatrix}\right)$ has Rayleigh quotient $5/29<1/5$ at $(5,-2)$ despite the bound $u^THu\ge p^2/5$. The 9-cycle has `0` valid 2-colorings out of `512` assignments versus `2` on the 8-cycle. obstructs: claiming universal polynomial-time sign removal (`FSP-MASTER-DICHOTOMY-REFUTED`), inferring ground-state lower bounds from subspace projection without complement gap verification, or bypassing QMA-hardness of continuum Coulomb problems from finite-graph witnesses.

**Lean / Rust / Receipt Pointers** [`odd_cycle_9_not_two_colorable`, `even_cycle_8_two_colorable`, `projected_lower_bound_fails_without_complement_gap`, `schur_square_completion_lower_bound`](lean4/ContainerlessSignPushforward.lean) · [`containerless_frontier_checks.py`](../../../../experiments/009_encryption/code/tests/containerless_frontier_checks.py) · [275-01.pdf](../../../../experiments/external_papers/openai_math_review/papers/275-01.pdf) · [275-02.pdf](../../../../experiments/external_papers/openai_math_review/papers/275-02.pdf).
