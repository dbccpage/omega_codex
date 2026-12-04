# Wave T2a integration report (TFQM and PFP Rust)

Date: 2026-11-11. Base: origin/main `b163f83` (wave T1, DER-330 third review with gated mutation receipts, DER-331). Branch: `claude/project-thread-0lequq`. Toolchain: Lean 4.33.0, core only, built with `lake`. Legacy sources, read-only: `theory_of_finite_quantum_mechanics@127b1519ded2786543d727ecb666dcdf079c1795` (TFQM, folders `dag/` and `code/` only) and `proposal_fidelity_protocol_pfp@8050c66900899771766f33e8f5fdd200b7dd9120` (PFP, Rust and contract files).

Scope: the first half of wave T2 (quantum boundary) in the slice list `T2_T4_SLICES.md` approved on 2026-11-11, with two pull requests per wave. T2a holds T07, T10, T11, T12, T21 and T22; T2b holds T08, T09, T13, T14, T23 and T24. Ids come from the block DER-250 to DER-329 and OWE-80 to OWE-109; T1 used DER-250 to DER-256.

## 1. Result

Six slices are built as seven new core-only Lean modules (510 theorems, 234 statement mutants) with six exact-arithmetic Python checks and their unit tests. T12 is two modules, a reusable Pauli-string carrier and the Jordan-Wigner module that imports it, so it has two nodes. Each module has a receipt written by `scripts/check_primitive_difference.py`, a mutation test and one DERIVED node (DER-257 to DER-263). No module imports Mathlib. Every theorem's axiom set is within `propext` and `Quot.sound`; `Classical.choice`, `sorryAx` and `native_decide` do not occur. Two fixtures in CarJordanWigner use `decide +kernel`, which adds no axiom.

Counts after the change: 480 nodes (was 473), 1523 edges (1477), 600 `requires_admission` edges (593), 407 DERIVED (400), 294 Lean modules in the inventory (287), 8676 theorems (8166), 400 perfected nodes in the tri-partite audit (393), 226 distinct Python check scripts (207), 295 registered checker modules (288). Each of the seven mutation suites has a gated execution receipt in `docs/gated_execution_receipts/` (`scripts/gated_execution.py record`), recorded on the committed sources. The count text in `dag/README.md` and in the DAG's `claim_hygiene_scope` is recomputed from these.

Each slice was written by one builder and attacked by a separate reviewer that did not write it, with the legacy sources, the module, the checks and the proposed node text. Round one: T12 VERIFIED with minor findings; T07, T10, T11, T21 and T22 PLAUSIBLE, each with one to three major findings. Each finding went back to the builder and the fix to the same reviewer. Final verdict of every slice: VERIFIED. The last T21 finding (a wording correction on the proxy matrix) and the last T11 and T10 wording items were text-only and were checked against the reviewer's statement without a further round.

## 2. Slice table

| Slice | Module | DER id | Theorems | Mutants | Python check | Review rounds |
|---|---|---|---|---|---|---|
| T07 | WitnessedDifference.TsirelsonOperatorSOS | DER-257 | 102 | 27 (9 decide, 18 refute) | `scripts/check_tsirelson_sos.py` (17 cases) | PLAUSIBLE (2 major), VERIFIED |
| T10 | WitnessedDifference.NoCloningStorage | DER-258 | 52 | 27 (6 decide, 21 refute) | `scripts/check_no_cloning_storage.py` (33 cases) | PLAUSIBLE (2 major), VERIFIED |
| T11 | WitnessedDifference.LocalTomographyTensor | DER-259 | 80 | 44 (10 decide, 34 refute) | `scripts/check_local_tomography.py` (18 cases) | PLAUSIBLE (4 major), VERIFIED |
| T12 | WitnessedDifference.PauliStrings | DER-260 | 38 | 22 (5 decide, 17 refute) | none (carrier) | VERIFIED (4 minor), VERIFIED |
| T12 | WitnessedDifference.CarJordanWigner | DER-261 | 66 | 41 (13 decide, 28 refute) | `scripts/check_car_jordan_wigner.py` (22 cases) | as above |
| T21 | WitnessedDifference.DropOneImports | DER-262 | 52 | 31 (6 decide, 25 refute) | `scripts/check_drop_one_imports.py` (13 cases) | PLAUSIBLE (2 major), PLAUSIBLE (1 major, text), VERIFIED |
| T22 | WitnessedDifference.ShadowPhaseBlindDescent | DER-263 | 120 | 42 (11 decide, 31 refute) | `scripts/check_shadow_descent.py` (18 cases) | PLAUSIBLE (3 major), VERIFIED |

Mutants follow the pattern of wave T1: each mutation test names the declaration where the first error must land; a decide mutant must fail with the decide-false message; a refute mutant carries `example (H : <mutated statement>) : False`, appended to the unmodified module, which must compile. In TsirelsonOperatorSOS each mutant is compiled on a copy of the module cut at the next section header after the mutated text; the reviewer compiled all 27 mutants full and cut and found the same first error in each pair.

## 3. What each node carries

- **DER-257, TsirelsonOperatorSOS.** In any ring with a star map satisfying the listed laws (`StarRingLaws`, no involution law needed), the Landau identity S^2 + [a0,a1][b0,b1] = 4 and the sum of hermitian squares S^2 + (1+p)^2 + (1-q)^2 = 8; for integer-valued positive functionals phi(S)^2 <= 8 phi(1)^2 and the PR value 4 is refused; Pauli settings in M2(M2(Z)) reach phi(S^2) = 8 phi(1) at Phi- while phi(S) is classical there; a permutation model where the settings neither commute nor anticommute; hermiticity of a0 is needed (phi(S) = 7 with phi(1) = 2); Z[zeta_8] and Z[sqrt 2] instances by scaling.
- **DER-258, NoCloningStorage.** Gram preservation alone forces orthogonal or equal inputs (`no_cloning_pair`); with the whole Gram matrix and a nonzero blank, cloning up to any scalars forces t(1-t) = 0 in cleared form; the six-state census is 10, not 13; an additive Int-valued Psi = 2 Phi clones |0>, |1>, |+> but no additive map clones the X and Z states together; classical storage total <= 6 E traceSum, sharp at Z storage, with three genuine refusals.
- **DER-259, LocalTomographyTensor.** Local tomography and Kronecker composition over Q(i) with cleared denominators: K_mul_iff (d = 0 or d = 2, for each fixed pair n, m >= 2), the real-qutrit deficit K_1(9) = K_1(3)^2 + 9, no rational real Pauli Y (R R = k^2 I with k != 0), the dephased Bell mixture witness value 0, product orthogonality, additive Kronecker uniqueness, and separability as nonnegative integer mixtures of Z[i] product projectors (weaker than separability over C).
- **DER-260, PauliStrings.** A carrier of n-qubit Pauli strings with phase, multiplication, adjoint and the action on basis states: `act_mul`, `act_faithful`, `mul_swap` (symplectic sign), `mul_assoc` for every length, and decided fixtures that pin the definitions. Later slices import it.
- **DER-261, CarJordanWigner.** For every n, the Jordan-Wigner Majoranas satisfy the Clifford relations, their ordered product is Z^n, the parity sectors have 2^(n-1) states each, and CAR holds per basis state and entrywise (`car_matrix`, `car_matrix_same`); matrix products of the creation and annihilation operators are decided for two and three modes; the Y-junction exchange sign is computed from the mask rule, not set.
- **DER-262, DropOneImports.** Drop-one countermodels for the dynamics and field imports: no rational square root of the swap, every Gaussian-rational square root is one of four, F3 not induced by a unitary (mod-3 descent) and by no antilinear map, transition-probability countermodels, the collapse-dilation census, inner derivations and the Hamiltonian generator at d = 2, and the two unital ring endomorphisms of Z[i]. The Python proxy matrix is labelled: only its QM-207 column reads shared matrix data.
- **DER-263, ShadowPhaseBlindDescent.** Row-sparse descent criteria over Int and Z[i], lumpability as the descent criterion and its Markov half (`descends_markov_iff`, `quotient_forgetting_markov`), phase averages as dephasing, l1 contraction, the population-kernel composition defect, the signed column shear that keeps mass but is not stochastic, and the labelled-reset countermodel for the instrument forget law.

## 4. Legacy and plan claims found weaker or false

1. **Six-state census (TFQM `tfq_2009`).** The record says 13 subsets are pairwise equal-or-orthogonal while listing 1 + 6 + 3; the census is 10.
2. **TFQM `test_no_cloning.py`.** Its "CNOT-style" basis cloner sends |10> and |11> to the same vector, and its classical countermodel is quadratic, not a linear copy.
3. **Bell-mixture witness (TFQM `qm_071:225`).** Shows Tr(F rho_C) = 1/4, an arithmetic slip; the source's own note at line 227 gives 0, as does the module.
4. **TFQM `test_import_independence.py`.** Boolean flag records whose diagonal pattern holds by construction. Replaced by computed proxies, with the remaining layout dependence stated.
5. **F3 attribution.** The antiunitary exclusion holds for every nonzero antilinear map because F3 is linear; the two-squares arithmetic is needed only for the unitary case.
6. **PFP pairing audit.** The joint-table check is as the PFP doc describes; its weak point is the declared marginal I/2, which every unital channel fixes, so a noisy local pairing also glues with the noiseless Bell table. The product-effect rank does not depend on the pairing.
7. **Instrument forget law (TFQM contextuality).** The source adaptive fixture has forgotten map [[1,1],[0,0]], the reset continuation times U(K) = I, so "not of product form" is false for it; a labelled-reset countermodel is carried instead.
8. **Amplitude damping (PFP).** "gamma = 9/25" is the survival amplitude squared; the decay probability is 16/25.
9. **PFP Tsirelson test.** The in-module test `l4_mutation_checks_f6d284ff` is a vacuous stub.
10. **TFQ-1184.** Cites a Lean declaration that does not exist.
11. **Plan premise, T11 and T21 research-map ref RT-07.** RT-07 is not a tomography or tensor node in `docs/research_map.md`; other refs are used.
12. **Draft statements corrected in review** (not legacy errors, recorded because the first statement compiled): a no-cloning-up-to-phase statement assuming only the cross Gram entry (countermodel: blank (1,1,2,3) on (5,0), (3,4)); two storage refusals that met every hypothesis after rescaling; a rational-instance edge that claimed more than a decided literal; a "count implies tomography" sentence that came from the slice row and is false as stated.

## 5. Owed and not carried

- **Owed, later ledger correction:** `fm/lean/Math/WitnessedDifference/ReconstructionClassification.lean` line 3 says the general rational positivity and Tsirelson operator theorem is not mechanized there; that remains true of that module, and a later correction should point it at DER-257. No existing module is edited in this wave.
- **Admissions:** the composite-pairing and frame-additivity readings stay with IMG-05 and IMG-04; DER-258, DER-259 and DER-263 extend to them and do not take those admissions, since a DERIVED node may depend only on OWED admissions.
- T07: the operator order statement S^2 <= 8, rational and complex states, the conductor and deficit results (Python only), the matrix-unit classification, a StarRingLaws instance for Z[zeta_8].
- T10: the family converse beyond CNOT, broadcasting, the 5/6 cloning fidelity, complete positivity of the measure-and-prepare maps.
- T11: the conditional tensor reconstruction (note under IMG-05), the Tiles entanglement (rests on the cited range criterion), the doubled hidden-coordinate model, cone and duality lemmas.
- T12: linear combinations, traces and the Clifford group action; spinful masks; braids, the Kitaev chain and fusion (slice T25); a general-n lemma for the matrix product reading (decided at n = 2 and 3).
- T21: a quarter step of the swap over Q(i), Stone's theorem, ray-map classification in general dimension, derivations for n > 2, Q8, realification beyond 2 x 2.
- T22: Haar averaging, descent through the normalised ray over Z[i], the weak-decoherence tensor residual on actual decoherence matrices, Lean versions of the channel shadow and Choi checks (exact Python only).

## 6. Checks run

On the branch: `lake build` (all roots), `scripts/check_primitive_difference.py --receipt` for the seven modules, `scripts/validate_derivation_dag.py --run-checks`, the full `unittest` suite, the seven mutation tests with `OMEGA_TEST_LEAN_MUTATIONS=1`, the six Python checks and their tests, and every `run:` step of `.github/workflows/verify-genesis.yml` in order (results in the pull request). Four theorem names ending in a prime (`ext'` twice, `sq_nonneg'`, `one_pow'`) were renamed before the receipts, because the receipt census cuts names at the prime.
