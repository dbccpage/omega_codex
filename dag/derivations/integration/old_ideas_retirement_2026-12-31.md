# Retirement of `experiments/old_ideas/` (2026-12-31)

**AuthorityEffect:** None. This note records why ten files were removed. It promotes no claim.

- Folder as removed: last changed by `083465b3e2` ("cleanup", 2026-12-29). Main at review: `939ad22498`.
- Inputs: an outside 10-file audit pasted by Jeremy (thread "Retire experiments/old_ideas after audit"), plus a separate line-by-line review of file 1, which that audit had missed.
- Result: no new theorem and no new algorithm in any of the ten files. Every file is removed. Git history keeps them (`git show 083465b3e2:experiments/old_ideas/<name>`).

## Receipt for each file

Blob = `git hash-object` at `083465b3e2`. The outside audit's blob column was wrong for all ten files, so these replace it.

| # | File | Blob | Lines | Finding | Kept |
|---|---|---|---|---|---|
| 1 | `001_problem_rust_cft_hamiltonian_simulation.rs` | `27fafb8134e2` | 418 | Reviewed here, see below. Float Ward-identity checker and a one-line Trotter "symmetry" stub. | Nothing. Two antibody proposals. |
| 2 | `master_l1_derivation.rs` | `fab7240de8db` | 1669 | Embedded 2026-03-18 audit JSON passed off as evidence; gauge selection uses imported couplings and a hand-tuned tie-break. Its Python twin was already decomposed into `atlas/ANA-200-SR-GR/code/python/`. | Nothing. |
| 3 | `forest_graph_harness.rs.draft` | `ebe3d61ba70b` | 80 | Unfinished: `INPUTS_SHA = "PENDING"`, no test bodies, parity check skipped when there are no links. The finishing plan (729 oriented four-vertex graphs, loops, digons) already lives in [lggr_forest_handoff/README.md](../06_wdp/lggr_forest_handoff/README.md). | Nothing; the plan there stands. |
| 4 | `Snake Lemma.md` | `ede956d1a881` | 317 | Textbook lemma; its integer cokernel code treats quotients of free Z-modules as free and checks exactness by rank only, so torsion vanishes. | Fixture owed: `Z --2--> Z` has cokernel `Z/2`, not 0. |
| 5 | `The Measure Problem in Quantum Gravity.md` | `766093bdf787` | 263 | "Derives" the Born rule while writing `<psi|T†T|psi>` into the decoherence functional; claims H¹ = 0 iff classical. | Nothing. |
| 6 | `Spectral Sequence of the 4E Cognitive Filtration.md` | `c4b63cec5b20` | 275 | The filtration is not kept by the coboundary; cognition labels on spectral-sequence pages. | Nothing. |
| 7 | `TQFT as Categorical Functor.md` | `ed99d9748237` | 342 | Textbook 2D TQFT classification with a wrong genus formula and `M_n(k)` listed among commutative Frobenius algebras. | Fixture owed: `k[x]/(x^n)` comultiplication, Z(Σ_g) = [0, n, 0, 0] for g = 0..3. |
| 8 | `application_atpds.md` | `f1be73929163` | 1178 | Database proposal, no code; its "proof" at L439-446 says the Fiedler sign cut is the minimum cut (it is a relaxation, not the minimum). | Nothing. |
| 9 | `application_bullshit_detection.md` | `578ba58adc49` | 698 | Equates H¹ = 0 with honesty; purity/entropy table at L58-62 calls independent true facts "bullshit". | Nothing. |
| 10 | `application_shell_company_detection.md` | `806104eba30b` | 972 | Puts ownership cycles in a `FinitePoset` (posets have no cycles); offensive "disruption" playbooks. | Nothing. |

Reviewer: Claude (Opus), from the pasted audit plus checks on main. Files 2-10: headline findings spot-checked against the line numbers quoted; the audit's numerical receipts (Fiedler 10-vertex example, density-matrix purities) were not re-run.

## File 1, line by line

`conformal_ward.rs` from anomalon's old kernel, header `status: Goo`. It does not build in this repository: it needs `pyo3`, its `#[pyfunction]`s are not in any `#[pymodule]`, and it is floats throughout.

To probe it, the `pyo3` attributes were stripped in a scratch crate (rustc 1.100.1, `cargo test`, exit 0). The file's own 7 tests pass. These probes show what those tests do not catch:

| Probe | Input | Output | Should be |
|---|---|---|---|
| Clamp breaks scaling | n = 2, Δ = 1/2, separation 0.5, λ = 2 | `check_scale` = false | true (scaling holds; `clamp(0,1)` at L99/L112 caps 0.5^(-1) = 2 at 1) |
| Wrong scaling law, n ≥ 3 | three fields, Δ = 1/2, λ = 2 | ratio 0.125; check expects 0.354 | product of pair blocks scales as λ^(-(n-1)ΣΔ), but L153 uses λ^(-ΣΔ), true only for n = 2 |
| Vacuous pass | Δ = 1 and Δ = 2 | correlator 0, `all_pass` = true | L103-104 returns 0 for unequal weights, so 0 = 0 on every check |
| Three-point block | structure constant -1 | 0 | -1·∏ (L236 clamps sign away); coincident points return 1 instead of failing |
| Trotter "Virasoro" stub | error -1, 0.049, 0.05 | true, true, false | No Hamiltonian, no Trotter step, no Virasoro algebra: L411 is `error < 0.05`. `conformal_noise_bound` returns its input. |

Also: translation and 1D "rotation" (a reflection) hold by construction because only `|x_i - x_j|` is used, so those two tests check nothing. `value` is never read. Header `content_hash e421ced6…` does not match the file (SHA-256 `15c8b26fa85c…`).

Nothing in the DAG mentions Virasoro or Ward identities, so nothing on main depends on it.

## Antibody proposals (not landed)

The outside audit proposed 12 antibodies. None is landed by this note. Several look close to existing EIS antibodies in `omega_engine_eis/antibodies/`; check those before adding:

| Proposed | Nearest existing | Witness |
|---|---|---|
| APPROXIMATION_AS_SYMMETRY_CERTIFICATE | `anti_scalar_proxy_theorem_substitution` | file 1 L411; file 8 L439-446 |
| FINITE_TEST_AS_UNIVERSAL_PROOF | `ab_vacuous_test_mock_facade`, `ab_finite_matrix_leak` | file 1: 7 tests pass, probes above fail |
| EMBEDDED_RESULT_AS_COMPUTED_RESULT | `anti_target_fitting_constant_compensation` | file 2 imported couplings |
| HISTORICAL_REPORT_AS_CURRENT_RECEIPT | none found | file 2 embedded JSON; file 1 stale `content_hash` |
| PID_FREE_QUOTIENT_CONFUSION, RANK_ERASES_TORSION | none found | file 4 |
| BORN_RULE_PREMISE_CIRCULARITY | none found | file 5 |
| COHOMOLOGY_AS_TRUTH, CONSISTENCY_AS_AUTHORITY | none found | files 9, 10 |
| MATHEMATICAL_LABEL_AS_ONTOLOGY | none found | files 6, 10 |
| NONCOMMUTATIVE_EXAMPLE_IN_COMMUTATIVE_CLASSIFICATION | none found | file 7 |
| FORGETFUL_SUMMARY_AS_LOSSLESS_REPRESENTATION | none found | file 8 |
