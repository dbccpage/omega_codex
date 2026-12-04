# Wave A integration report (LGGR, PFP, CW)

Date: 2026-11-10. Base: origin/main `a1d892f` (wave 2 merged), the commit the ids were assigned against. Branch: `claude/project-thread-ywdc2y`; pull request: the draft pull request opened from this branch. Toolchain: Lean 4.33.0, core only, built with `lake`. Legacy sources, read-only: `local_green_global_red_lggr@0b026fac77076df047bcc77f2dfd6533d9e91f11` (LGGR), `proposal_fidelity_protocol_pfp@8050c66900899771766f33e8f5fdd200b7dd9120` (PFP, Rust out of scope) and the Cognitive Warfare repository `@15df75f8c153e30a7f5902447fef7e310ed10b2d` (CW). Inputs: `PLAN.md`, `waveA.json` and `units/` in this folder.

## 1. Result

All 10 slices of `waveA.json` are built: 8 new core-only Lean modules (187 theorems, 108 statement mutants), one exact-arithmetic Python check (A09) and one text-only slice (A10, seven node texts). Each Lean module has a receipt written by `scripts/check_primitive_difference.py`, a mutation test and one DERIVED node (DER-114 to DER-121). No module imports Mathlib. Every theorem's axiom set is within `propext` and `Quot.sound`; the 12 theorems of A05 use no axiom. No existing file under `lean4/` was changed, and the receipt of `ProjectionObstruction.Curvature.CurvedDerivation` still verifies. No slice is REFUTED.

Counts after the change: 320 nodes (was 312), 993 edges (961), 439 `requires_admission` edges (430), 294 DERIVED (286), 191 Lean modules (183), 4257 theorems (4070), 289 perfected nodes in the tri-partite audit (281), 64 distinct Python check scripts (54).

Each Lean slice was written by one worker and then attacked by a separate reviewer that did not write it. The reviewer got the legacy sources, the module and its docstring, and tried to show that a statement is weaker than claimed, vacuous, mislabelled, or carries a hypothesis it does not need (attack list in section 7). A09 and A10 were reviewed the same way against their own claims. Findings were fixed by the lead; where a statement changed (A06) or a review ended REFUTED (A06, A09, A10), the same reviewer ran a second round.

## 2. Slice table

| Slice | Module or script | DER id | Theorems | Axioms seen | Mutants | Review | Status |
|---|---|---|---|---|---|---|---|
| A01 | WitnessedDifference.CycleL1Minimum | DER-114 | 43 | 1 none, 14 {propext}, 28 {Quot.sound, propext} | 15 fail | no break; 3 wording points, fixed; second round: 3 resolved, 1 new wording point, fixed | **VERIFIED** |
| A02 | ProjectionObstruction.DualWitness.GeneralCertificate | DER-115 | 18 | 5 none, 13 {Quot.sound, propext} | 12 fail | no break; 3 minor points, fixed | **VERIFIED** |
| A03 | WitnessedDifference.ContextParityCertificates | DER-116 | 25 | 8 none, 1 {propext}, 16 {Quot.sound, propext} | 12 fail | no break; 1 note, no change needed | **VERIFIED** |
| A04 | WitnessedDifference.ActionSufficiency | DER-117 | 25 | 4 none, 14 {propext}, 7 {Quot.sound, propext} | 14 fail | no break; 2 notes, no change needed | **VERIFIED** |
| A05 | WitnessedDifference.UniversalImageDescent | DER-118 | 12 | 12 none | 11 fail | no break; 2 minor points, fixed | **VERIFIED** |
| A06 | WitnessedDifference.RepresentativeCalibration | DER-119 | 28 | 4 none, 5 {propext}, 19 {Quot.sound, propext} | 15 fail | REFUTED (sharpness weaker than the legacy), fixed; second round no break | **VERIFIED** |
| A07 | ProjectionObstruction.Curvature.CurvatureCochain | DER-120 | 18 | 4 none, 1 {propext}, 13 {Quot.sound, propext} | 13 fail | no break; 2 minor points, fixed | **VERIFIED** |
| A08 | WitnessedDifference.ToleranceHolonomyBound | DER-121 | 18 | 6 none, 3 {propext}, 9 {Quot.sound, propext} | 16 fail | no break | **VERIFIED** |
| A09 | scripts/check_cf_negative_mass.py | evidence on DER-94 | none (11 certified LP cases, 22 unit tests) | n/a | 15 negative controls reject | pass 2: VERIFIED; first round REFUTED on one missing negative control, fixed | **VERIFIED** |
| A10 | text of 7 DAG nodes | no new node | none | n/a | n/a | pass 2: VERIFIED; first round REFUTED on one clause of TFQ-0549, fixed | **VERIFIED** |

Columns. Axioms seen: number of theorems per axiom set, from the receipt. Mutants: statement mutations that must fail to compile, run with `OMEGA_TEST_LEAN_MUTATIONS=1`; all fail. Review: outcome of the independent rounds.

Status rule. **VERIFIED**: the mechanical checks pass, the last review round left no open major finding, and every result the spec asks for is carried. **PLAUSIBLE**: the same, except that something could not be checked or is carried only in part. **REFUTED**: a carried statement is false. For A01 the reviewer's own word was PLAUSIBLE in both rounds, each time for wording of the docstring and not for a Lean statement; the four wording points are fixed and the last edit (two sentences) was not reviewed a third time.

## 3. Restatements, and legacy claims found weaker or false

These are differences between what the legacy text says and what compiles here. Each is also in the module docstring.

**A01 (CycleL1Minimum).**

- Weights are `Int` with `0 <= wmin <= w e` instead of `Nat` with `w e > 0`: the lower bound needs only nonnegativity, and the positive case is a special case.
- Uniqueness (`cycle_unique_residual`) is stated for the residual, because potentials are unique only up to an additive constant. The spec's hypothesis `h != 0` is not used by the argument and is dropped. The hypothesis is `cost = w j * |h|` on a strictly lightest edge `j`; that this value is the minimum is `cycle_minimum`.
- The unit-weight corollary needs no `k >= 1`.
- The legacy margin lemma reads its sign bit as the sign of an optimal residual. The inequality holds for every choice of the bits; nonnegative weights are needed (`margin_needs_nonneg_weight`).
- Legacy defect: the scene's "nearest coboundary" (`land_cycle_witness`) is not unique under equal weights. `tie_two_minimisers` gives two minimisers with different residuals on the unit triangle.
- The plan's statement "the CUT is not an L1 projection" is a finding of the audit (unit PFP-03, corrected by its verifier), not a legacy sentence, and it holds only relative to weights (1, 2, 2): the scene declares no weights, and under unit weights the CUT is a minimiser. The module says so. The fixture uses claims (1, 3, 0) instead of the legacy (1, 1, 1) so that the spread residual (2, 1, 1) is integral; its costs under (1, 2, 2) are 4 (minimum), 8 (CUT) and 6 (spread).

**A02 (GeneralCertificate).**

- The legacy file works on lists with residual `omega + D p`. Here the carrier is `Fin m -> Int` with `finSum` and residual `K - M gamma`, so that the result plugs into `DualWitnessCertificateCore`.
- `applyM` is arbitrary: only annihilation by the witness `Y` (the cocycle condition) is assumed. The legacy length hypotheses disappear with the `Fin m` carrier.
- `DualWitnessCertificateCore.ofBoxCocycle` builds a certificate whose `weak_duality` field is derived by `weak_duality_of_box_cocycle`; it takes no weak-duality argument.
- Zero-weight refusal is carried as a general lemma (`box_zero_weight_forces_zero`) plus decided fixtures, not as the legacy quotient-norm statement.
- Omega defect fixed by this slice: `WeakDuality.weak_duality_bound` has the form `h -> h`, and the `weak_duality` field was supplied by whoever built a certificate.

**A03 (ContextParityCertificates).**

- LGGR `pairwise_compatible_three_cycle_contextual_obstruction`, part 2, computes `2 - 1 - 1 - 1 = -1` on constants and mentions no global table and no marginal: vacuous for the claim. Here `specker_no_global_table` takes the twelve marginal equations as hypotheses; only two nonnegativity hypotheses (`d000`, `d111`) are needed, and `specker_needs_nonneg` shows they are.
- LGGR `mermin_peres_magic_square_parity_obstruction`, part 1, is constant arithmetic on fixed signs with no assignment quantified. PFP `ds_qm120` bundles a conjunct (row-sum parity equals column-sum parity) that is a tautology and is not used. Only the non-existence statement is carried (`mermin_peres_no_assignment`, 512 cases by `decide` over `Bool`).
- The PFP yaml fixture for GHZ holds no sign table. The sign convention is fixed in the module and `ghz_flipped_control` shows the statement depends on it.
- The general part (`double_count_degree`, `parity_certificate_sound`, `no_odd_size_certificate`) is quantified over arbitrary context lists and valuations; the degree is `List.count` on the flattened incidence list, so a repeated ray counts twice (`double_count_needs_nodup`).

**A04 (ActionSufficiency).**

- CW `policy_iff_fibers` uses `Classical.choice` and `Classical.choose`. Here the policy is built by search on a listed carrier with a declared default action, with no choice.
- The policy ranges over `dflt :: acts`. The unrestricted iff holds only when `acts` lists every action (`policy_iff_fibers_complete`); with an unrestricted policy and a restricted right-hand side the forward direction would be false, and the legacy statement has no action list.
- `empty_action_no_policy` shows that the default is an admission: on an empty action type the fibre condition holds vacuously and no policy exists.
- Cost fixture: task act or identify among three models, comparison class the 9 non-repeating adaptive trees over tests t1 (price 1) and t2 (price 10), cost the worst-case path price. `allTrees_complete` states that the list is the whole class; the minima are 1 (`act_min_cost`) and 11 (`identify_min_cost`). The ratio 11 belongs to this fixture only.
- The full-signature corollary is carried as an instance on the fixture, as the spec asks (a fixed declared witness family); the query special case is general (`query_policy_iff_fiberConstant`).

**A05 (UniversalImageDescent).**

- Names changed (`allAlong`, `PropFiberConstant`); universe-polymorphic in `Type u`, `Type v`, `Type w`.
- Composition is stated as `allAlong (r o q) A z <-> allAlong r (allAlong q A) z` (the legacy direction is swapped); equalities of functions are not carried because they need `funext` and `propext`. All 12 theorems are free of axioms.
- The legacy mixed-fibre obstruction is not restated: it is `ZeroEquivalence.unary_no_factor_of_witness`, which is cited. Its effect on `allAlong` is `mixed_fiber_exact_fails`.
- The legacy statements carry an authority reading; it is dropped. The LGGR and PFP copies of the source file are byte-identical.

**A06 (RepresentativeCalibration).**

- Legacy defect: `example_complete` compares `zeroSpec` with itself. The fixture here uses a detector that is a different function from the specification (`fixture_det_differs`).
- Legacy defect: `disjointClasses` quantifies over class values `c1 != c2`, so the list `[[1], [1]]` satisfies it (`repeated_legacy_disjoint`) while one probe meets both entries (`repeated_one_probe`). "Minimum number of probes = number of classes" is false under the legacy notion.
- Three notions are therefore kept apart. The counting statements (`meets_length`, `min_probes`) use position-wise `List.Pairwise` disjointness. `sharpness` assumes only that every other listed class is apart from the missed one, which both notions imply. `valid_iff_meets` uses the legacy distinct-values apartness, and `overlap_valid_not_meets` shows it is needed.
- The first version stated sharpness under position-wise disjointness, which made it weaker than the legacy theorem. The reviewer refuted it; the fix above was re-reviewed without a break.
- The lower bound uses an own `del` instead of `List.erase`: the core `List.erase` lemmas depend on `Classical.choice`.
- `min_probes` names its task (a probe set that validates every class-constant detector), comparison class (all probe lists) and cost (list length); minimum, certificate characterisation and attainment are new relative to the legacy file.

**A07 (CurvatureCochain).**

- Fibre `Int` instead of an abelian group; the legacy file closes its goals with Mathlib's `abel`.
- Additivity is the named hypothesis `RespectsSub f` (`f (x - y) = f x - f y`).
- `delta2_delta1_eq_commutator_of_additive` derives `delta_2 delta_1 t = [K, t]` from `RespectsSub T.rBA` and `RespectsSub t.tBA` only. `cancel_hypothesis_of_additive` derives the hypothesis `h_cancel` of the existing `delta2_delta1_eq_commutator_core`, and `delta2_delta1_eq_commutator_core_of_additive` feeds it in. The existing theorem and its receipt are unchanged.
- Each of the two additivity hypotheses is shown needed by a decided countermodel, and so is additivity in the triple identity `d1 d0 = K`.
- `quad_delta2_curvature_eq_zero` is `regge_bianchi_identity_unconditional` in quad-restriction form and inherits its hypothesis on `rBA`. The legacy scalar fixture of ledger row PO001-C12 is reproduced (value 6); the degree-2 quotient is not carried (the ledger itself says it is not generic).

**A08 (ToleranceHolonomyBound).**

- Legacy defect: `false_green_holonomy` states only `0 < k * eps`, and `false_green_local` only `natAbs eps <= natAbs tau`. Neither ties a field on a cycle to its holonomy. Here `local_green_global_red` is one statement: a field that is green on every edge and whose holonomy is the sum of the drifts.
- Legacy `sharp_cycle_attains` covers sign +1 on every edge only. `sharp_field_attains` holds for arbitrary signs and tolerances. No least-upper-bound claim is made beyond attainment.
- `holonomy_bound` is over arbitrary edge lists with greenness as the only hypothesis (`bound_fails_without_green` shows it is needed). Both positivity hypotheses of the witness are shown needed (`witness_needs_edge`, `witness_needs_positive_m`).
- The sign is a `Bool` read by `sgn`, not an `Int` with a side condition; the legacy triple is a record.

**A09 (CF against negative mass).**

- No legacy number is wrong: packing, CF and N_min are reproduced exactly for isotropic CHSH at six visibilities (CF = max(0, 2v - 1), N_min = max(0, v - 1/2)), Mermin p* (45/64, 19/64, 25/256), the three-party Q_{5/8} (3/4, 1/4, 1/8) and the five-setting case (227/925, 698/925, 167/925, so CF - 4 N_min = 6/185).
- Legacy weakness: `lggr_vii_core.py` returns CF and N_min from hard-coded formulas, and `verify_pstar_separation_Summary` checks no-signalling and constants only. Optimality was never certified there. Here every value is an exact LP optimum certified by a primal and a dual with equal values.
- Legacy claim false: "CF = Phi_w / 2". Two disjoint PR boxes have L1 distance 4 to the local set (legacy measure and exact LP minimum with a certified dual) and CF 1.
- The repository solver returns an empty dual, so the script finds the dual itself and accepts it only through its own `verify_dual` (`A^T y <= c` on every column and `b.y` equal to the value).
- The five-setting LPs take about 2.5 minutes to solve from scratch. The default run instead re-verifies the stored primal and dual certificates against LPs rebuilt from the formulas (under 1 s); `--full` re-solves and requires the fresh certificates to equal the stored ones.

## 4. Contradictions with the DAG text and with earlier Omega results

Found by the audit and confirmed against the Lean files; the first seven are corrected by A10 (text only, evidence in `research/reviews/2026-11-10-legacy-lggr-pfp-cw-text-corrections.md`).

1. **TFQ-0608.** `delta2_delta1_eq_commutator_core` takes `h_cancel`, which is its own goal after unfolding; the proof is `exact h_cancel`. On its own the node carried no identity. A07 supplies the derivation; the node text now says so, and no longer reads the identity as a Regge deficit.
2. **TFQ-0326.** `weak_duality_bound` is `dual <= primal -> dual <= primal`, and `weak_duality` was a supplied field. A02 derives it.
3. **DER-51.** The text called `C^1 / im(d0)` the first cohomology and wrote the exact sequence as `ker(kappa) = im(d0)`. In `Obstruction.lean` the quotient is `Q1` and `H1` is the kernel of `kappa` inside it.
4. **DER-47.** The title spoke of a rooted spanning tree, fundamental chords and a unique tree-zero representative. `RootGaugeNormalization.lean` has a root-star gauge on complete tables and none of those.
5. **TFQ-0601.** The text placed `delta_2 K = 0` in `StrictCompletion.lean`, which declares no curvature cochain. The identity is in TFQ-0682 and, in quad form, in DER-120.
6. **TFQ-0549.** The docstring of `rp2_delta1_double_right_inverse` reads `delta^1 * R = 2 * I` as `H^2(RP^2; Int) = 0`. That is false (`Z/2`; the right inverse is over the rationals). The node text records it; the Lean docstring waits for wave B slice B12. The reviewer of A10 added that `rp2TotalBoundary` is a standalone definition that no theorem ties to the table.
7. **IMG-05.** "dimension-6 obstructions" for mutually unbiased bases: no obstruction is known; whether 4 exist in dimension 6 is open.

Observed during this wave and not changed (outside the listed scope):

- `StrictCompletion.diamond_path_independence` (line 31) returns its own hypothesis.
- The title of TFQ-0682 says "unconditional"; `regge_bianchi_identity_unconditional` takes `h_linear`.
- The first sentence of TFQ-0601 speaks of saturated chains; the module states existence and uniqueness of the composite for one composable pair, and the laws of a given `StrictCompletion` structure.
- The derivation papers that mirror the statements of DER-47, TFQ-0326, TFQ-0549, TFQ-0601 and TFQ-0608, and the generator scripts that hold the same strings (`scripts/generate_wdp_derivation_papers.py`, `scripts/author_m4_papers.py`), still carry the old wording. Only the DER-51 paper, which A10 names, was changed.
- `lean4/ProjectionObstruction.lean` (the umbrella module) does not import the two new `ProjectionObstruction` modules; they are lakefile roots.

## 5. Per-slice detail

### A01: `WitnessedDifference.CycleL1Minimum` (DER-114)

- File `fm/lean/Math/WitnessedDifference/CycleL1Minimum.lean`, receipt `docs/wdp_cycle_l1_minimum_verification.json`, mutation test `tests/test_cycle_l1_minimum_mutations.py`. Copy share against the legacy text: 5.3%.
- Legacy sources: `PFP@8050c66:papers/pfp/004_pfp_native_verification_and_evidence_custody/lean4/SparseLanding.lean`; `PFP@8050c66:papers/pfp/004_pfp_native_verification_and_evidence_custody/lean4/SparseLandingGeneral.lean`; `PFP@8050c66:papers/pfp/004_pfp_native_verification_and_evidence_custody/docs/completion_supplement.md`; `PFP@8050c66:papers/pfp/publication/author_review_2026_10_23/027/paper.md:Theorem 2`; `PFP@8050c66:education/004_oepfp/math/10_finite_qm_certificate_scope.md:Worked example`; `PFP@8050c66:education/004_oepfp/curriculum/scenes/scene1_symbol_game_state_machine.py:269`; `PFP@8050c66:wiki/Rewriting-PFP-Graph-Prompts.md:Prompt 3-4`.
- Layer `4_LOCAL_GLOBAL_AND_L1_GEOMETRY`, code `PFP-CYCLE-L1-MINIMUM-LIGHTEST-EDGE`. Edges in: DER-51 (derives), DER-50 (extends_to), DER-14 (extends_to).
- Theorems carried: 43. Main statements: `cobd_sum_zero`, `cycle_lower_bound`, `cycle_attained`, `cycle_minimum`, `cycle_unit_minimum`, `cycle_unique_residual`, `margin_le_dirDeriv`, `c4_minimum`.
- Negative fixtures and countermodels: `tie_two_minimisers`, `cut_not_minimal`, `proj_not_minimal`, `cut_unit_weights_cost`, `c4_dual_conservation_fails`, `margin_needs_nonneg_weight`.
- Admissions: `S0_lean_core_host`, `S5_additive_cost_target` (DAG); chosen carrier: Nat-indexed Int functions read only below k; Q results follow by clearing denominators (stated, not formalised); sign and support bits in the margin lemma are supplied data (named in the docstring).
- Axioms seen: 1 none, 14 {propext}, 28 {Quot.sound, propext}.
- Mutations: 15 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review (PLAUSIBLE): All main theorems are stated for arbitrary k with the quantifiers the docstring claims, hold with axioms only propext and Quot.sound, and every hypothesis I tried to drop is needed (countermodels compile). Fixture arithmetic (tie, C4, CUT/projection 4/8/6, duals) recomputes correctly. Only minor wording and provenance issues; the legacy 'CUT is not an L1 projection' attribution could not be located in the cited sources. Second round (PLAUSIBLE): the three points are resolved; one new wording point (the docstring attributed the fixture's unit-weight minimum 4 to the scene's own data) is fixed.
- Not carried: rational or real-valued statements (clearing denominators is stated, not formalised); the convexity closure of the legacy Theorem 5.3 prose; the least-squares spread as a checked weighted minimiser (only its stationarity data, `proj_stationary`); graphs other than the cycle.
- Status: **VERIFIED**.

### A02: `ProjectionObstruction.DualWitness.GeneralCertificate` (DER-115)

- File `lean4/ProjectionObstruction/DualWitness/GeneralCertificate.lean`, receipt `docs/po_dual_witness_general_certificate_verification.json`, mutation test `tests/test_po_dual_witness_general_certificate_mutations.py`. Copy share against the legacy text: 6.8%.
- Legacy sources: `PFP@8050c66:papers/non_pfp/001_l1_native_cohomology/lean4/l1c_general_certificate.lean:general_finite_certificate_optimality`; `PFP@8050c66:papers/non_pfp/001_l1_native_cohomology/lean4/l1c_general_certificate.lean:dot_le_weighted_l1_norm`; `PFP@8050c66:papers/non_pfp/001_l1_native_cohomology/lean4/l1c_t02_quotient_norm.lean:zero_weight_refusal_counterexample`.
- Layer `3_FINITE_OBSTRUCTION_AND_GAUGE`, code `PO-DUAL-WITNESS-GENERAL-BOX-COCYCLE-CERTIFICATE`. Edges in: TFQ-0326 (extends_to), TFQ-0544 (extends_to).
- Theorems carried: 18. Main statements: `dotProduct_le_weightedL1`, `dotProduct_residual`, `weak_duality_of_box_cocycle`, `ofBoxCocycle_optimal`, `triangleBoxCertificate_agrees`, `triangleBoxCertificate_optimal`, `box_zero_weight_forces_zero`.
- Negative fixtures and countermodels: `zeroWeight_residual_invisible`, `box_fails_at_zero_weight`, `bound_fails_without_box`, `weak_duality_fails_without_box`, `cocycle_fixture_not_cocycle`, `weak_duality_fails_without_cocycle`.
- Admissions: `S0_lean_core_host` (DAG); Int carrier at common denominator scale; applyM arbitrary: only annihilation by Y assumed; weights are Nat (named in the docstring).
- Axioms seen: 5 none, 13 {Quot.sound, propext}.
- Mutations: 12 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review (VERIFIED): weak_duality_of_box_cocycle genuinely derives the inequality from the box and cocycle hypotheses via finSum lemmas; applyM is arbitrary but the cocycle hypothesis (Y annihilates applyM gamma for all gamma) is not the conclusion. Both negative fixtures are real single-hypothesis countermodels; each of box, cocycle, gap is needed for ofBoxCocycle_optimal (countermodels compiled). Axioms are propext and Quot.sound only. Only minor wording and legacy-scope gaps.
- Not carried: the cocycle-necessity countermodel family (wave B slice B01); the PFP-12, PFP-17 and PFP-27 countermodels; existence or construction of dual witnesses; strong duality.
- Status: **VERIFIED**.

### A03: `WitnessedDifference.ContextParityCertificates` (DER-116)

- File `fm/lean/ContextParityCertificates.lean`, receipt `docs/wdp_context_parity_certificates_verification.json`, mutation test `tests/test_context_parity_certificates_mutations.py`. Copy share against the legacy text: 9%.
- Legacy sources: `PFP@8050c66:workflows/tasks/certified_challenges/c027_kochen_specker_contextuality/judge_packet/checkers/exact_checker.py:verify_exact`; `PFP@8050c66:workflows/tasks/certified_challenges/c027_kochen_specker_contextuality/CHALLENGE.md:section 9`; `PFP@8050c66:ops/lean4/quantum_mechanics/DerivationDagQMClosure.lean:ds_qm120_mermin_peres_f2_no_global_section`; `PFP@8050c66:operads/tests/fixtures/prompt_hierarchy/p_qm_230_ghz_mermin_paradox.binding.yaml`; `LGGR@0b026fa:lean4/LggrVIII.lean:mermin_peres_magic_square_parity_obstruction`; `LGGR@0b026fa:lean4/LggrVIII.lean:pairwise_compatible_three_cycle_contextual_obstruction`.
- Layer `3_FINITE_OBSTRUCTION_AND_GAUGE`, code `WDP-CONTEXT-PARITY-CERTIFICATES-GENERIC`. Edges in: DER-94 (extends_to), TFQ-0690 (extends_to).
- Theorems carried: 25. Main statements: `sum_flatten`, `double_count_degree`, `total_even`, `parity_certificate_sound`, `even_contexts_of_odd_size`, `no_odd_size_certificate`, `mermin_peres_no_assignment`, `ghz_no_sign_assignment`, `specker_no_global_table`.
- Negative fixtures and countermodels: `odd_degree_valuation`, `even_count_valuation`, `even_size_triangle`, `double_count_needs_nodup`, `mermin_peres_even_control`, `ghz_flipped_control`, `specker_two_pairs_table`, `specker_needs_nonneg`.
- Admissions: `S0_lean_core_host` (DAG); parity and sign constraints supplied as bits, not derived from Pauli operators; valuations are Nat-valued; degree is List.count on the flattened incidence list; a repeated ray counts twice; contexts are List Nat; Bool bits; Int masses scaled by 2; GHZ sign convention sgn false = 1, sgn true = -1 (named in the docstring).
- Axioms seen: 8 none, 1 {propext}, 16 {Quot.sound, propext}.
- Mutations: 12 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review (VERIFIED): The module compiles unchanged; the main theorems quantify over arbitrary context lists, valuations and assignments and use only propext and Quot.sound (the decided Bool and sign theorems use no axioms). No vacuity, droppable hypothesis, or sign-convention error was found; the negative fixtures decide what the docstring says.
- Not carried: the PFP `verify_exact` orthogonality-graph colouring, its 60-ray cap and refusal codes; derivation of the parity data from Pauli operators; the quantum eigenvalue pins of the GHZ yaml.
- Status: **VERIFIED**.

### A04: `WitnessedDifference.ActionSufficiency` (DER-117)

- File `fm/lean/Math/WitnessedDifference/ActionSufficiency.lean`, receipt `docs/wdp_action_sufficiency_verification.json`, mutation test `tests/test_action_sufficiency_mutations.py`. Copy share against the legacy text: 2%.
- Legacy sources: `CW@15df75f:lean4/Finite.lean:policy_iff_fibers`; `CW@15df75f:documentation/programme/research_core.md:sections 3-5`; `CW@15df75f:documentation/programme/claims.md:ACT-04,ACT-05,ACT-06`; `CW@15df75f:fixtures/institution.json`; `CW@15df75f:witnessed_decisions/demo.py:main`.
- Layer `3_POST_SEAL_SEPARATION_AND_RETENTION`, code `CW-ACTION-SUFFICIENCY-HELLY2-ACT1-ID11`. Edges in: TFQ-0626 (derives), DER-11 (extends_to), DER-52 (extends_to).
- Theorems carried: 25. Main statements: `policy_iff_fibers`, `policy_iff_fibers_complete`, `query_policy_iff_fiberConstant`, `act_min_cost`, `identify_min_cost`, `allTrees_complete`.
- Negative fixtures and countermodels: `empty_action_no_policy`, `helly_no_common_action`, `helly_no_constant_policy`, `stop_not_acting`, `t2_alone_acting`, `t1_alone_not_identifying`, `t2_alone_not_identifying`.
- Admissions: `S0_lean_core_host` (DAG); DecidableEq on report type; listed carriers (List P, List Act); Bool-valued permissions; declared default action dflt; deterministic truthful test table with Boolean outcomes; Nat prices 1 and 10; comparison class: non-repeating adaptive trees over {t1,t2}; cost: worst case over m1,m2,m3 of path price (named in the docstring).
- Axioms seen: 4 none, 14 {propext}, 7 {Quot.sound, propext}.
- Mutations: 14 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review (VERIFIED): All main theorems compile and depend only on propext/Quot.sound. policy_iff_fibers is a genuine iff on arbitrary carriers (default included on both sides, so not vacuous); the Helly-2 fixture matches institution.json; allTrees is complete for exactly the stated class (non-repeating trees over t1,t2) and both minima (1 and 11) have a lower bound over that class and an attaining tree. Only minor observations.
- Not carried: the general no-solution certificate ACT-06; the `demo.py` receipts and budgets; the legacy fixed (non-adaptive) costs; other fixtures.
- Status: **VERIFIED**.

### A05: `WitnessedDifference.UniversalImageDescent` (DER-118)

- File `fm/lean/Math/WitnessedDifference/UniversalImageDescent.lean`, receipt `docs/wdp_universal_image_descent_verification.json`, mutation test `tests/test_universal_image_descent_mutations.py`. Copy share against the legacy text: 1.2%.
- Legacy sources: `LGGR@0b026fa:papers/100_role_non_impersonation_and_authority_preservation/lean4/AuthorityDescent.lean:lawvere_adjunction,descent_soundness,descent_maximality,exact_preservation_iff_fiber_constant,descent_composition,descent_conjunction`; `PFP@8050c66:papers/non_pfp/012_role_non_impersonation_and_authority_preservation/lean4/AuthorityDescent.lean (mirror)`.
- Layer `6_WDP_CANONICAL_CHAPTER`, code `WDP-ALL-ALONG-IMAGE-ADJUNCTION`. Edges in: DER-43 (extends_to), TFQ-0626 (extends_to), TFQ-0660 (extends_to).
- Theorems carried: 12. Main statements: `allAlong_adjunction`, `allAlong_greatest_sound`, `allAlong_exact_iff`, `propFiberConstant_iff_descent`, `allAlong_comp`, `allAlong_and`.
- Negative fixtures and countermodels: `offImage_vacuous`, `mixed_fiber_exact_fails`, `disjunction_not_distributed`.
- Admissions: `S0_lean_core_host` (DAG); Prop-valued predicates, no decidability assumed; report map q is given, not constructed; Bool-valued reports with a x = true as predicate in the bridge (named in the docstring).
- Axioms seen: 12 none.
- Mutations: 11 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review (VERIFIED): All statements match the docstring: the adjunction is a full iff for arbitrary X, Y, A, B; greatest_sound is a real soundness-plus-maximality pair; the exactness iff is two-directional; the Bool bridge is a nontrivial equivalence (case analysis, not Iff.rfl). The three countermodels each do the job stated; everything compiles axiom-free.
- Not carried: function-equality forms of composition and conjunction; the existential left adjoint.
- Status: **VERIFIED**.

### A06: `WitnessedDifference.RepresentativeCalibration` (DER-119)

- File `fm/lean/Math/WitnessedDifference/RepresentativeCalibration.lean`, receipt `docs/wdp_representative_calibration_verification.json`, mutation test `tests/test_representative_calibration_mutations.py`. Copy share against the legacy text: 6.3%.
- Legacy sources: `LGGR@0b026fa:papers/190_authority_firewall_and_verification_limits/lean4/Calibration.lean:calibration_from_representatives,representatives_from_calibration,sharpness`; `PFP@8050c66:papers/non_pfp/011_authority_firewall_and_verification_limits/lean4/Calibration.lean (mirror)`; `PFP@8050c66:workflows/wf41_detector_adequacy_and_two_signal_admission/README.md`.
- Layer `6_WDP_CANONICAL_REPLAY_AND_BRIDGE`, code `LGGR-REPRESENTATIVE-CALIBRATION-MINIMUM-PROBES`. Edges in: DER-69 (extends_to), TFQ-0589 (extends_to).
- Theorems carried: 28. Main statements: `calibration_complete`, `calibration_converse`, `sharpness`, `valid_iff_meets`, `meets_length`, `heads_meets`, `heads_length`, `min_probes`.
- Negative fixtures and countermodels: `overlap_flip_not_constant`, `overlap_valid_not_meets`, `repeated_legacy_disjoint`, `repeated_not_disjoint`, `repeated_one_probe`, `nonconstant_det_fails`, `fixture_det_differs`, `fixture_sharp`.
- Admissions: `S0_lean_core_host` (DAG); classes as a declared finite List (List Nat) over Nat; Bool-valued spec and detector; class-constancy of spec and detector assumed, not checked against a mechanism; position-wise disjointness and nonempty classes for the counting statements; distinct-values apartness for the validity characterisation (named in the docstring).
- Axioms seen: 4 none, 5 {propext}, 19 {Quot.sound, propext}.
- Mutations: 15 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review, first round: REFUTED. `sharpness`, `flip_const`, `meets_of_valid` and `valid_iff_meets` assumed position-wise disjointness, a strengthening that made sharpness strictly weaker than the legacy theorem; the reviewer recompiled them under the legacy hypothesis. Fixed as described in section 3. Second round after the fix: Pass 2 on the revised text: sharpness now assumes only hap (every other listed class apart from miss), which is implied by DistinctApart (the legacy disjointClasses), so it is at least as strong as the legacy sharpness. DistinctApart in valid_iff_meets and Disj in meets_length/min_probes are each shown needed by countermodels; the docstring matches the Lean. Axioms: propext and Quot.sound only.
- Not carried: multi-valued detectors; classes derived from a mechanism; detectors off the listed elements.
- Status: **VERIFIED**.

### A07: `ProjectionObstruction.Curvature.CurvatureCochain` (DER-120)

- File `lean4/ProjectionObstruction/Curvature/CurvatureCochain.lean`, receipt `docs/po_curvature_curvature_cochain_verification.json`, mutation test `tests/test_po_curvature_cochain_mutations.py`. Copy share against the legacy text: 15.9%.
- Legacy sources: `PFP@8050c66:papers/non_pfp/004_from_covering_edge_descent_complexes_to_functorial_presheaves_and_coherence_defects/lean4/CurvatureCochain.lean:TripleRestriction.d1_d0_eq_curvature,QuadRestriction.d2_curvature`; `PFP@8050c66:papers/non_pfp/004_from_covering_edge_descent_complexes_to_functorial_presheaves_and_coherence_defects/lean4/CurvedDerivation.lean:delta2_delta1_eq_commutator`; `PFP@8050c66:papers/non_pfp/004_from_covering_edge_descent_complexes_to_functorial_presheaves_and_coherence_defects/covering_edge_descent_claim_ledger.md:PO001-C12`.
- Layer `3_FINITE_OBSTRUCTION_AND_GAUGE`, code `PO-CURVATURE-CURVATURE-COCHAIN`. Edges in: TFQ-0608 (derives), TFQ-0682 (derives), TFQ-0601 (extends_to).
- Theorems carried: 18. Main statements: `triple_d1_d0_eq_curvature`, `triple_d1_d0_vanishes_iff_flat`, `quad_delta2_curvature_eq_zero`, `delta2_delta1_eq_commutator_of_additive`, `delta2_delta1_eq_commutator_core_of_additive`, `delta2_delta1_flat`.
- Negative fixtures and countermodels: `non_additive_triple_countermodel`, `non_additive_rBA_not_respectsSub`, `non_additive_rBA_countermodel`, `non_additive_tBA_countermodel`, `quad_general_nonzero_fixture`, `legacy_fixture_not_flat_not_zero`.
- Admissions: `S0_lean_core_host` (DAG); fibre fixed to Int; additivity RespectsSub as a named hypothesis (named in the docstring).
- Axioms seen: 4 none, 1 {propext}, 13 {Quot.sound, propext}.
- Mutations: 13 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review (VERIFIED): delta2_delta1_eq_commutator_of_additive derives the identity from RespectsSub rBA and RespectsSub tBA alone, with no cancellation hypothesis; both hypotheses are needed (decided countermodels violate exactly one each). Data of the PO001-C12 fixture matches the legacy test and ledger (value 6). Axioms are only propext and Quot.sound. Only minor wording gaps.
- Not carried: general abelian-group fibres; the degree-2 quotient; the other legacy corollaries of `d2_curvature_eq_lower_curvature_difference`.
- Status: **VERIFIED**.

### A08: `WitnessedDifference.ToleranceHolonomyBound` (DER-121)

- File `fm/lean/Math/WitnessedDifference/ToleranceHolonomyBound.lean`, receipt `docs/wdp_tolerance_holonomy_bound_verification.json`, mutation test `tests/test_tolerance_holonomy_bound_mutations.py`. Copy share against the legacy text: 4.5%.
- Legacy sources: `LGGR@0b026fa:papers/090_representation_abundance_is_not_physical_authority/lean4/Representation.lean:cycle_defect_bound,sharp_cycle_attains`; `LGGR@0b026fa:papers/090_representation_abundance_is_not_physical_authority/representation_abundance_is_not_physical_authority.md:Theorem 3.2`; `LGGR@0b026fa:papers/090_representation_abundance_is_not_physical_authority/code/tests/test_representation_abundance.py:test_false_green`; `PFP@8050c66:papers/non_pfp/015_representation_abundance_is_not_physical_authority (byte-identical mirror)`.
- Layer `4_LOCAL_GLOBAL_AND_L1_GEOMETRY`, code `LGGR-TOLERANCE-SUM-HOLONOMY-BOUND-LOCAL-GREEN-GLOBAL-RED`. Edges in: DER-15 (extends_to), DER-50 (extends_to).
- Theorems carried: 18. Main statements: `holonomy_bound`, `sharp_field_attains`, `local_green_global_red`, `two_green_fields_differ`.
- Negative fixtures and countermodels: `witness_needs_edge`, `witness_needs_positive_m`, `bound_fails_without_green`, `hexagon_zero_tolerance_no_witness`, `mixed_sign_constant_field`.
- Admissions: `S0_lean_core_host` (DAG); Int scaling of rational data by a common denominator; edge list as declared readout of a cycle; sign set by construction (Bool orientation); tolerances as Nat (named in the docstring).
- Axioms seen: 6 none, 3 {propext}, 9 {Quot.sound, propext}.
- Mutations: 16 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review (VERIFIED): All main theorems compile with axioms only propext and Quot.sound. holonomy_bound is over arbitrary edge lists with greenness as the sole hypothesis; sharpness holds for arbitrary signs and tolerances; local_green_global_red is one conjunction and both positivity hypotheses are shown needed by fixtures. No defect found.
- Not carried: closure and edge-simplicity of the walk (the edge list is a declared readout); rational data without scaling; the survivor-count and coboundary statements of the same legacy file.
- Status: **VERIFIED**.

### A09: `scripts/check_cf_negative_mass.py`

- Files: the script, `tests/test_cf_negative_mass.py` (22 tests) and `docs/cf_negative_mass_fixture.json` (values, SHA-256 digests of every certificate, and the sparse five-setting certificates). Both the script and the test are on the `python_checks` list of DER-94, as the acceptance asks.
- Legacy sources: `CW@15df75f:papers/003_bell_positive_extensions_and_projection_residuals/code/bell_certificates.py:check,isotropic`; `CW@15df75f:papers/003_bell_positive_extensions_and_projection_residuals/data/five_setting_certificates.json`; `CW@15df75f:papers/research/2026_10_23_rsi_review/supplied_packet/reproduce_findings.py`; `LGGR@0b026fa:papers/070_lggr_vii_projection_residuals_and_witness_composition/code/lggr_vii_core.py`; `LGGR@0b026fa:lean4/LggrVII.lean:ghz_rnd2_cf_gt_two_neg_mass_and_order_reversal`. No legacy data file is loaded; every table is rebuilt from formulas.
- Exact `Fraction` arithmetic throughout, solved with `wdp.obstruction.solve_standard_lp`, primal checked by `verify_standard_lp`. A table is accepted only after nonnegativity, normalisation and no-signalling are checked; any entry that is not an `int` or a `Fraction` is refused. A unit test scans the script for true division and for binary floating-point constants.
- Results: section 3. The bound CF <= (m - 1) N_min holds on every computed case; it is checked as an inequality on instances, not derived.
- Negative controls (15, all reject): forged dual, dual with the wrong value, forged primal, dual with the right value that is infeasible in one column (packing and negative-mass LP), three duals that each violate exactly one column of a small system, signalling table, non-normalised table, string and bool entries, negative entry. The unit tests add a binary floating-point entry, forged and malformed stored certificates, and a forged fixture copy.
- Review, first round: REFUTED on a test weakness, not on a number: the forged-dual controls changed `b.y`, so they were rejected by the value test, and a copy of the script without the dual-feasibility test still passed every dual control. The feasibility test itself was correct. The same-value and column-isolation controls were added, stored-certificate parsing now fails as a certificate error, and `--fixture` now selects the stored certificates. Second round (VERIFIED): Second pass: the major test gap is closed. Removing dual feasibility, skipping the first, last or slack columns now fails dedicated controls and tests; the new same-value forger keeps b.y, violates a named column and the real verify_dual rejects it; ten forged fixture copies passed through --fixture are all refused with exit 1; no true division, float or the hygiene words. One residual minor gap: a mutation that skips a single middle column of the real LP is not detected. Known limit: a change to `verify_dual` that skips one particular middle column of a large LP is not caught by a dedicated control.
- Not carried: quantum realisability of any table; the GHZ rnd2 point of `LggrVII.lean` (out of scope); the 78-case SciPy fixture of CW paper 003; `constructive_cf_from_signed_extension`; any Lean statement about CF.
- Status: **VERIFIED**.

### A10: text corrections

- Seven nodes: DER-51 (title and one fragment), DER-47 (title and statement), TFQ-0601 (statement), TFQ-0608, TFQ-0326 and TFQ-0549 (appended notes), IMG-05 (one phrase). The DER-51 derivation paper mirrors the two changed lines. No status, bucket, edge, id or Lean file changed.
- Evidence, old and new texts: `research/reviews/2026-11-10-legacy-lggr-pfp-cw-text-corrections.md`.
- Review, first round: REFUTED on one clause (the TFQ-0549 note said `rp2_column_sum_even` carries the statement that a single-triangle indicator is not an integer coboundary; the theorem states only that the column sums are even) plus three wording points. All four were corrected. Second round (VERIFIED): Second pass: the four rewritten items are all supported by the Lean. No false statement found in the new TFQ-0549, TFQ-0608 and TFQ-0601 texts, the 'Observed while checking' paragraph or the 'Independent review' paragraph.
- TFQ-0601 and TFQ-0608 cite DER-120, and TFQ-0326 cites DER-115. If the ids move at merge time, these three references move with them.
- Status: **VERIFIED**.

## 6. Shared registries and decisions taken by the lead

- `lakefile.toml`: six roots appended to `WitnessedDifference`, two to `ProjectionObstruction`.
- `scripts/check_primitive_difference.py`: eight `MODULES` and eight `RECEIPTS` entries appended.
- `dag/derivation_dag.json`: eight nodes, eight inventory entries, 32 edges (9 `requires_admission`, 23 `derives` or `extends_to`) appended; DERIVED count 286 to 294; the seven A10 texts; two entries appended to the `python_checks` of DER-94. CRLF kept.
- `scripts/wdp_adversarial_critiques.py`: `_LEGACY_WAVEA_ADV1` and `_LEGACY_WAVEA_ADV2` appended (both adversaries); `dag/test_gap_catalog.*` and `dag/tripartite_correspondence_audit.*` regenerated with their original line endings.
- Hardcoded counts updated in the six count tests and in the CI assert on `len(checker.MODULES)`.
- Edges: a `derives` edge is used only where the module imports the source node's module (A01 from DER-51; A02 from TFQ-0003; A04 from TFQ-0626; A05 from TFQ-0593; A07 from TFQ-0608 and TFQ-0682). Every other attachment of `waveA.json` is `extends_to`. A06's attachment to TFQ-0684 was dropped: the node is unrelated to the module. A02 also depends on TFQ-0003 and A05 on TFQ-0593 through imports that `waveA.json` did not list.

Changes outside the files the prompt lists, for the author to accept or reject:

1. `scripts/check_wave2_and_po.py`: the hardcoded census of `ProjectionObstruction` receipts goes from 22 to 24. Without it `validate_derivation_dag.py --run-checks` fails, because A02 and A07 add two receipts.
2. `.github/workflows/verify-genesis.yml`: one added step that runs the eight new mutation tests with `OMEGA_TEST_LEAN_MUTATIONS=1`, after the wave 2 step of the same kind. Without it the mutants are skipped in CI.
3. The branch is `claude/project-thread-ywdc2y`, not `claude/lggr-pfp-cw-waveA`: the session that ran this wave can push to that branch only.

## 7. Verification

Run on the branch head, Lean 4.33.0:

- `lake build WitnessedDifference ProjectionObstruction`: completes (202 jobs).
- `python3 scripts/check_primitive_difference.py --module <M> --verify-receipt <receipt>`: exit 0 for the eight new modules and for the six imported modules that have a receipt (`Obstruction`, `ZeroGap`, `ProposalAdmissionBridge`, `Descent`, `CurvedDerivation`, `ReggeBianchi`; `DiscreteLinearSystem` holds definitions only and is checked through `ZeroGap`).
- The eight mutation tests with `OMEGA_TEST_LEAN_MUTATIONS=1`: 108 mutants fail to compile, 8 unmodified modules compile.
- `python3 scripts/validate_derivation_dag.py --run-checks`: valid, 64 Python checks executed.
- `python3 -m unittest discover -s tests`: 584 tests, OK, 83 skipped (the Lean mutation tests without the environment variable). The three shallow-clone failures of `test_verify_genesis_record` did not occur in this full clone.
- `python3 scripts/check_cf_negative_mass.py`: PASS in about 14 s; `--full` was run by the worker (about 156 s, certificates identical to the stored ones).
- Text lint: the claim-hygiene words of the validator do not occur in the new docstrings or DAG texts; the retired four-letter label occurs nowhere in the added lines; the regenerated catalog files keep CRLF.

Reviewer attack list (Lean slices): statement against docstring, quantifier by quantifier; vacuity and joint satisfiability of hypotheses; removal of each hypothesis in a scratch copy; comparison with the legacy theorem; whether each countermodel violates exactly the hypothesis it is said to drop; degenerate definitions; minimum claims (lower bound over a stated class plus an attaining witness); layer and wording; `#print axioms` on the main theorems.

## 8. What remains, ranked

1. **B01, certificate countermodels** (unlocked by A02): cocycle necessity as a family, zero gap without balance, the integrality gap. A02 has single-instance countermodels only. Next step: a worker brief from `PLAN.md` row B01 importing `GeneralCertificate`.
2. **B12, the RP^2 docstring** (unlocked by A10): correct the docstring of `rp2_delta1_double_right_inverse`, re-receipt `WdpBatch2`, and either tie `rp2TotalBoundary` to the table by a theorem or drop the non-coboundary reading.
3. **The mirrored derivation papers and their generators** for DER-47, TFQ-0326, TFQ-0549, TFQ-0601 and TFQ-0608: a text-only follow-up that needs the author's approval because the files are outside this wave.
4. **B18, the CF tables in Lean** (unlocked by A09): the exact primal and dual certificates for Mermin p* and Q_{5/8} now exist as rationals and can be checked by `decide` on an `Int` scale.
5. **B13, Tseitin handshake parity** (unlocked by A03's `double_count_degree` and `total_even`).
6. Omega-side texts noted in section 4 (TFQ-0682 title, TFQ-0601 first sentence, `diamond_path_independence`).
7. Items not carried, per slice (section 5); none blocks a wave B slice.

The other wave B slices (B02 to B11, B14 to B17) did not depend on wave A and stay as planned.
