# Wave B integration report (LGGR, PFP, CW)

Date: 2026-11-10. Base: origin/main `f2e7db4`, the commit the ids were assigned against. Branch: `claude/project-thread-5gm1tz`; pull request: #36. Toolchain: Lean 4.33.0, core only, built with `lake`. Legacy sources, read-only: `local_green_global_red_lggr@0b026fac77076df047bcc77f2dfd6533d9e91f11` (LGGR), `proposal_fidelity_protocol_pfp@8050c66900899771766f33e8f5fdd200b7dd9120` (PFP), `cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence@15df75f8c153e30a7f5902447fef7e310ed10b2d` (CW). Specification: `research/integration/legacy_2026-11-10/waveB.json`.

Re-integration. The wave was built and reviewed against main `6c70ac0`, where its ids were DER-122 to DER-136. Legacy integration wave 3 (#37) merged first as main `f2e7db4` and took DER-122 to DER-149. Main was then merged into this branch, the shared registries (lakefile, checker tables, DAG, adversary tables, count tests, workflow, catalogs) were taken from main, and the wave B entries were appended again: ids DER-150 to DER-164, every hardcoded count recomputed, the tri-partite audit and then the gap catalog regenerated. No Lean source and no receipt of this wave changed in the merge, and the results in section 7 are those of the merged tree. Counts and ids below are the ones after the merge.

## 1. Result

All 18 slices of `waveB.json` are built: 15 new core-only Lean modules (415 theorems, 312 statement mutants), two exact-arithmetic Python checks (B14, B15) and one correction of an existing module (B12: one docstring, one new theorem, a regenerated receipt). Each new module has a receipt written by `scripts/check_primitive_difference.py`, a mutation test and one DERIVED node (DER-150 to DER-164). No module imports Mathlib. Every theorem's axiom set is within `propext` and `Quot.sound`; `Classical.choice`, `sorryAx` and `native_decide` do not occur. B18 decides its 64-term checks with `decide +kernel`, which evaluates in the kernel and adds no axiom.

Counts after the change: 363 nodes (was 348), 1166 edges (1115), 509 `requires_admission` edges (494), 337 DERIVED (322), 234 Lean modules in the inventory (219), 5795 theorems (5379), 332 perfected nodes in the tri-partite audit (317), 113 distinct Python check scripts (94), 235 registered checker modules (220).

Each slice was written by one worker and then attacked by a separate reviewer that did not write it. The reviewer got the legacy sources, the new module or script and the proposed node text, and tried to show that a statement is weaker than claimed, vacuous, mislabelled, or carries a hypothesis it does not need (attack list in section 7). In the first round seven slices were REFUTED (B01, B02, B04, B05, B06, B07, B17) and two were PLAUSIBLE (B08, B10). Each was fixed by its worker and reviewed again by the same reviewer, up to three rounds, until the reviewer could not break it. B11 and B16 were VERIFIED in the first round, but their minor points changed statements, so they also got a second round. The final verdict of every slice is VERIFIED. Section 3.2 lists what the reviews removed.

## 2. Slice table

| Slice | Module or script | DER id | Theorems | Axioms seen | Mutants | Review rounds | Status |
|---|---|---|---|---|---|---|---|
| B01 | ProjectionObstruction.DualWitness.CertificateCountermodels | DER-150 | 28 | 7 none, 2 {propext}, 19 {Quot.sound, propext} | 27 fail | REFUTED, then VERIFIED | **VERIFIED** |
| B02 | WitnessedDifference.ObserverCoverage | DER-151 | 20 | 1 none, 5 {propext}, 14 {Quot.sound, propext} | 17 fail | REFUTED, then VERIFIED | **VERIFIED** |
| B03 | WitnessedDifference.AdaptiveQueryBudget | DER-152 | 17 | 7 none, 3 {propext}, 7 {Quot.sound, propext} | 21 fail | VERIFIED | **VERIFIED** |
| B04 | WitnessedDifference.FiberMinimaxAcceptor | DER-153 | 35 | 18 none, 17 {Quot.sound, propext} | 24 fail | REFUTED, then VERIFIED | **VERIFIED** |
| B05 | ReportGroundedImprovement | DER-154 | 14 | 14 {Quot.sound, propext} | 16 fail | REFUTED, then VERIFIED | **VERIFIED** |
| B06 | WitnessedDifference.SignedGraphBalance | DER-155 | 43 | 11 none, 12 {propext}, 20 {Quot.sound, propext} | 20 fail | REFUTED twice, then VERIFIED | **VERIFIED** |
| B07 | WitnessedDifference.InvolutionCancellation | DER-156 | 25 | 2 none, 6 {propext}, 17 {Quot.sound, propext} | 21 fail | REFUTED, PLAUSIBLE, then VERIFIED | **VERIFIED** |
| B08 | WitnessedDifference.DetectorAdmissionLemmas | DER-157 | 42 | 22 none, 6 {propext}, 14 {Quot.sound, propext} | 35 fail | PLAUSIBLE twice, then VERIFIED | **VERIFIED** |
| B09 | WitnessedDifference.KernelJoin | DER-158 | 20 | 4 none, 10 {propext}, 1 {Quot.sound}, 5 {Quot.sound, propext} | 14 fail | VERIFIED | **VERIFIED** |
| B10 | WitnessedDifference.AnnulusRepairMinimum | DER-159 | 20 | 4 none, 6 {propext}, 10 {Quot.sound, propext} | 18 fail | PLAUSIBLE, then VERIFIED | **VERIFIED** |
| B11 | WitnessedDifference.RecordDetermination | DER-160 | 15 | 15 none | 16 fail | VERIFIED twice | **VERIFIED** |
| B12 | WitnessedDifference.WdpBatch2 (existing) | TFQ-0549 (existing node) | 27, one new | new theorem: {Quot.sound, propext} | n/a | VERIFIED | **VERIFIED** |
| B13 | WitnessedDifference.TseitinParity | DER-161 | 25 | 7 {propext}, 18 {Quot.sound, propext} | 19 fail | VERIFIED | **VERIFIED** |
| B14 | scripts/check_l1_cochain_classifier.py | evidence on TFQ-0544 | none (17 fixtures, 39 unit tests) | n/a | 19 refusal controls refuse | VERIFIED twice | **VERIFIED** |
| B15 | scripts/check_cycle_balance_phi1.py | evidence on TFQ-0549 | none (15 fixtures, 42 unit tests) | n/a | 20 refusal controls refuse | VERIFIED | **VERIFIED** |
| B16 | WitnessedDifference.EvaluatorGluingDefect | DER-162 | 56 | 42 none, 1 {propext}, 13 {Quot.sound, propext} | 27 fail | VERIFIED twice | **VERIFIED** |
| B17 | WitnessedDifference.CompletionRelativeObstruction | DER-163 | 22 | 3 none, 11 {propext}, 8 {Quot.sound, propext} | 17 fail | REFUTED, then VERIFIED | **VERIFIED** |
| B18 | WitnessedDifference.CfNegativeMassFixtures | DER-164 | 33 | 12 {propext}, 21 {Quot.sound, propext} | 20 fail | VERIFIED | **VERIFIED** |

Columns. Axioms seen: number of theorems per axiom set, from the receipt. Mutants: statement mutations that must fail to compile, run with `OMEGA_TEST_LEAN_MUTATIONS=1`; all fail. Review rounds: the reviewer's verdict in each round, in order.

Status rule (slice level). **VERIFIED**: every unit goal of the slice in `waveB.json` is carried by a statement or a check that the reviewer could not break, the mechanical checks pass, and no blocker or major finding is open. **PLAUSIBLE**: a unit goal is carried only in part, or something could not be checked. **REFUTED**: a carried statement is false, vacuous or mislabelled. The reviewers did not see the plan, so after the reviews the lead compared the unit goals of all 18 slices with the theorem lists and fixtures. One gap was found: the plan asks B14 for K9 and 6 x 6 torus fixtures and the first build had a triangle and a square only. The two fixtures were added and sent back to the B14 reviewer (section 5). No slice ends below VERIFIED. A unit goal counts as carried in the form recorded under "Restated" in section 5; where such a restatement weakens the form of a goal, section 3.1 says so (the B06 item: gives an odd closed walk where the plan says odd cycle). Legacy claims are marked one by one in section 3.1; parts of legacy results that go beyond the unit goals and are not carried are listed per slice under "Not carried" in section 5.

## 3. Restatements, and legacy claims found weaker or false

The restatements of each slice are listed in section 5 and in each module docstring. This section marks the legacy and plan claims that did not survive as stated, then lists what the reviews removed from the first builds, then the restatements that recur.

### 3.1 Legacy and plan claims, marked

Marks. **REFUTED**: the claim as stated is false, vacuous or mislabelled; the defect is named and the true version is carried. **STRENGTHENED**: the legacy statement is true but weaker than its own text; the full form is carried. **PLAUSIBLE**: the claim is carried in part; the missing part is named and nothing in this wave asserts it.

REFUTED as stated:

1. **B17, `reflection_descent_criterion` (vacuous).** It states that `ReflectionDescent` is equivalent to the body of its own definition and is closed by `rfl`. `not_FinDesc_iff` moves a negation through an existential and has no other content. Neither is carried as a result.
2. **B15, the legacy `Phi1` computation (never ran).** `compute_phi1` raises `NameError` at the pinned revision, as the plan's verifier had noted, and the repository stores no verified receipt for the chord-square candidate (receipt 04 is marked UNVERIFIED). `Phi1` is rebuilt from its description. The legacy also took the cocycle row from the transform `U` without checking it; the script re-checks it against `d2` and `z`.
3. **B03, `fixture_no_allowed_query_refuses` (mislabelled).** The statement is `possible fixtureObserve [] fixtureDone 4 Finset.univ = false`: the refusal for the empty allowed list at budget 4, not for "no allowed query" in general, as the plan's verifier had noted. It is carried as `fixture_empty_allowed_refuses`.
4. **B04, the second conjunct of the legacy `streaming_observer_fiber_minimax_monotonicity` (no content).** `q_max - q_min >= 0` restates the hypothesis `q_min <= q_max`. Dropped.
5. **Omega, the docstring of `rp2_delta1_double_right_inverse` (false).** It read a rational right inverse as `H^2(RP^2; Int) = 0`. Corrected by B12 (section 4, item 1).

STRENGTHENED:

6. **B02, legacy Proposition 4.3 as formalised.** The legacy Lean conclusion is `∃ obs ∈ bundle, ∃ w > 0, w * |v'| <= weightedNorm obs.weights c + obs.tol`: the weight is not tied to the observer, so whenever the statement holds it holds with `w = 1`, and it says no more than the unit-weight bound. `bundle_relative_non_tearing` here carries `o.weights[k]? = some w` in its conclusion.
7. **B05, the finite-carrier bound.** The legacy bound `k <= card` is not sharp. The sharp form `k < n` is carried, with `finite_carrier_bound_sharp`.
8. **B16, the Bool key.** The legacy argues from three pairwise distinct diagnostic classes that a Bool key is not enough. Four classes occur, so a three-valued key also fails and four values suffice (`no_bool_key_exact`, `no_three_valued_key_exact`, `key4_exact`). Several legacy proofs use `Classical.choice`; the ones here do not.
9. **B18, the four optimum values.** The LGGR statement `ghz_rnd2_cf_gt_two_neg_mass_and_order_reversal` hard-codes them. Here they follow from primal and dual certificates through general weak-duality lemmas, for every positive `Int` scale.
10. **B04, the two-pair error floor.** The disjointness hypothesis of the legacy theorem is not used by the hit count. It is needed only for the count of distinct error states, where `shared_state_countermodel` shows that it cannot be dropped.
11. **B02, `ceiling_bounds_each`.** The admissibility half of its ceiling-admitted hypothesis is never used; restated from the ceiling alone as `max_bounds_each`.
12. **B08, Lemma A part 2.** It holds for the current two-signal table without the legacy restriction to low or medium severity. The table A.1 of the legacy Paper 003 and the current gate are different tables; both are defined and `tables_differ_iff` locates the difference.
13. **B13, the odd-charge direction.** The legacy states "unsatisfiable iff odd total charge" for connected graphs as a specification (CHALLENGE.md section 3 item 4, TASK.md) and checks eight instances by SAT and DRAT; it has no derivation. Here the odd-charge direction is a theorem for every well-formed edge list, without connectivity.

PLAUSIBLE (carried in part; the missing part is not claimed):

14. **B13, the converse** (even total charge on a connected graph is satisfiable). A legacy specification, not derived there or here.
15. **B06, gauge or odd cycle.** The legacy `classify_sign_gauge` returns a simple odd cycle found by breadth-first search. `gauge_or_odd_closed_walk` gives a closed walk that need not be simple and takes the root walks as supplied data; the spanning-forest construction is not carried.
16. **B04, the minimax.** The per-fibre floor and its attainment at the midpoint are carried. That the infimum over all decoders on a finite history set is half the maximal width is not, and neither are randomized decoders.
17. **B08, Hill thresholds.** Natural exponents only. The exponent 5/2, the real-valued threshold, the second half of Lemma B part 2 and the exact ceiling form of the bounded-sensor count for `t != 1/2` are not carried.
18. **B01 and B10, the L1 minima.** Stated over `Int` potentials at a fixed scale. The rational or real optimum and LP strong duality are not carried.
19. **B18.** Optimality is over `Int` vectors at every positive scale, which covers rational data; no real-valued statement is made. `CF <= 7 N_min` for `p*` and the 5 x 5 and chained 3 x 3 tables are not carried in Lean (the 5 x 5 values are checked by the Python script that wave A merged).
20. **B12, `H^2(RP^2; Int) = Z/2`.** The module has a class of order dividing 2 that is not zero. That it generates the cokernel is the standard value and is not derived.
21. **B17, the 2-adic limit `-1/3`.** The completion is prose; the Lean statements are the finite stages and the absence of an integer solution.
22. **B16, the evaluated-mass inequality.** The finite counting form only; the real-weighted form is not carried.
23. **B05, the charged horizon.** The legacy text is Mathlib source that was not elaborated; the statement here is new and core-only, and the purification-event count is not carried.
24. **B14, the higher-genus benchmark.** K9 and the 6 x 6 torus are rebuilt with supplied certificates (optima 61/12 and 29/20, the values of the legacy receipt). The legacy tests of these instances assert a positive optimum and a zero gap, not the value. The third instance (dense spine, 25/4) is not rebuilt.

Not a defect: in the branch without `D1` the legacy `classify_cochain` returns the status NONREPAIRABLE with the text that no cohomology classification is made. The B14 script names that branch `NONEXACT_NO_H1_CLAIM` and keeps NONREPAIRABLE for the certificate status. That is a renaming, not a correction.

### 3.2 Defects in the first builds that the reviews removed

- Unused hypotheses in main theorems: B01 (`triSys_lower_bound`), B05 (`charged_horizon_sharp`), B02 (`max_bounds_each`, inherited from the legacy), B08 (`hill_half_count_attained`).
- A conclusion that said no more than the unit-weight bound: B02 (weight untied, inherited from the legacy).
- A vacuous fixture: B17 (a completeness hypothesis that is false for the carrier).
- A gate weaker than its soundness theorem needs: B07 (duplicate-freeness not checked).
- An admission that smuggled in a restriction: B06 (one root forced a connected graph).
- Text that credited a theorem or fixture with more than it states: B04 (decidability), B06, B10 (a fixture read as a necessity statement), B11 (an unfolding called an iff, a gate statement without its maximality half).
- A legacy result dropped without being listed: B08 (Lemma B part 3).
- Three malformed 41-character revision hashes (B04, B05, B09).

### 3.3 Restatements that recur

- **Integer scaling.** Rational legacy data are carried as `Int` or `Nat` at a stated scale (B01, B04, B06, B07, B08, B10, B18). No real-valued statement is made. B18 quantifies over every positive scale, which is the rational statement in `Int` form; the other slices fix the scale, and the passage from rational data by clearing denominators is stated and not formalised.
- **Lists in place of `Finset` and `Fintype`.** Carriers are lists or `Fin n` with explicit enumerations (B03, B05, B07, B13, B17).
- **Supplied witnesses in place of search.** Duals, primal points, pairings, root walks and certificate vectors are supplied and checked (B01, B06, B07, B10, B18); no solver is formalised.
- **Minimum claims.** Each one names the task, the comparison class and the cost, and has a lower bound over that class plus an attaining witness (B01, B03, B06, B08, B10, B16, B18). Where only a bound is shown the text says so.

## 4. Contradictions with the DAG text, with earlier Omega results, and with the plan

1. **TFQ-0549 and `WdpBatch2` (Omega side, corrected by B12).** The docstring of `rp2_delta1_double_right_inverse` read the decided identity `delta^1 * R = 2 * I_10` as `H^2(RP^2; Int) = 0` with a right inverse over `Int`. That is false: the right inverse is over the rationals and the standard value is `Z/2`. The docstring now says what the identity gives. The second gap recorded in wave A, that no theorem tied `rp2TotalBoundary` to the table, is closed by the new theorem `rp2_single_triangle_not_integer_coboundary`. Evidence: `research/reviews/2026-11-10-wdpbatch2-rp2-docstring-correction.md`.
2. **`rp2_column_sum_even` (Omega side, not edited).** Its docstring says each column sum is "an even integer in {-2, 0, 2}"; the theorem states only that it is even. Outside the listed scope.
3. **The derivation paper of TFQ-0549** (`dag/derivations/06_wdp/tfq_0549_wdp_degree_k_torsion_balance.md`) still mirrors the older node text. Outside the listed scope.
4. **No statement of an existing Omega theorem was found false in this wave.** Seven slices import an existing module and use its results as stated: B01 (`weak_duality_of_box_cocycle`, DER-115), B04 (`fiber_diameter_le`, TFQ-0660), B05 (`pigeonhole_inj_le`, DER-26), B09 (`KernelLe`, TFQ-0553), B10 (`dual_certificate_lower_bound`, `matching_certificate_is_optimal`, DER-51), B11 (`allAlong_maximal`, DER-118), B13 (`total_even`, DER-116).
5. **B10 and the reading of "repair cost 9".** The minimum L1 residual over `Int` potentials is 9 and the zero potential attains it (`residual_at_zero`), so the minimum equals the L1 norm of the cochain: on this fixture the best repair is no repair. The legacy test name speaks of a certified cost of nine, which is consistent, but the fixture does not show a repair that improves on the input.
6. **Against the plan (`waveB.json`).** B16: the plan states the Bool-key result from three pairwise distinct diagnostic classes; four occur, so the least exact key has four values (a sharpening, not a contradiction). B18: the lead's assignment suggested the scale 256 as an example; `p*` has entries with denominator 768, so the tables are carried at scale 768. B09: the plan asked to reuse `OccurrenceLadder.mergeA` and `mergeB`; the module uses local readouts with the legacy partitions, which are the same up to relabelling. B17: the plan attaches OWE-10 (continuum completeness) and its verifier calls that attachment tenuous; the thread is 2-adic and no such edge is made. B14, B15 and B18: the unit-level target paths of the plan differ from its slice-level targets; the slice-level targets are used. The two unit goals of B18 describe the Fraction check that wave A merged (`scripts/check_cf_negative_mass.py`, DER-94); the slice target is the Lean module. The other differences between the plan's attach lists and the edges are in section 6.

## 5. Per-slice detail

### B01: `ProjectionObstruction.DualWitness.CertificateCountermodels` (DER-150)

- File `lean4/ProjectionObstruction/DualWitness/CertificateCountermodels.lean`, receipt `docs/po_dual_witness_certificate_countermodels_verification.json`, mutation test `tests/test_po_dual_witness_certificate_countermodels_mutations.py`. Copy share against the legacy text: 0.0%.
- Legacy sources: `PFP@8050c66:ops/research_papers/domain/coda/dual_witness.py:ExactDualWitnessValidator.verify`; `PFP@8050c66:ops/research_papers/infrastructure/rust_bridge/fallback_evaluator.py:solve_l1_dual_witness`; `PFP@8050c66:papers/pfp/008_pfp_mssn_tower_challenges_and_retraction_benchmarks/lean4/FlowCertificate.lean:own_neg_*`; `PFP@8050c66:pfp/documentation/oepfp_v1_1_rc_specification.md:section 8`; `PFP@8050c66:papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/mechanism_recreation_design.md:C004,C005`; `PFP@8050c66:workflows/tasks/certified_challenges/c011_cycle_rank_ladder_coboundary_repair/CHALLENGE.md`; `PFP@8050c66:papers/non_pfp/002_l1_obstruction_framework/code/tests/test_004_l1_obstruction_framework.py:test_primal_residual_divergence_non_equivalence_counterexample,test_overlapping_cycle_holonomy_counterexample`.
- Layer `3_FINITE_OBSTRUCTION_AND_GAUGE`, code `PFP-DUAL-WITNESS-CERTIFICATE-COUNTERMODELS`. Edges in: DER-115 (derives), TFQ-0003 (derives), DER-51 (extends_to), TFQ-0544 (extends_to), OWE-01 (requires_admission).
- Theorems carried: 28. Main statements: `box_and_zero_gap_do_not_certify`, `zero_gap_without_balance`, `integrality_no_certificate`, `triSys_lower_bound`, `diamond_optimum`, `triangle_211_optimum_not_divergence_free`, `overlap_optimum`, `triangle_coboundary_0_1_2`.
- Restated against the legacy:
  - Primal and dual values are recomputed from gauge and witness, not caller-supplied.
  - The legacy mut fixture and priceMatches are dropped (two clauses; no Omega field).
  - Integrality is over Int gauges only; the rational gauge giving 0 is prose.
  - The legacy d0* of a cycle is stated as is_cocycle form dot c (M gamma) = 0.
  - KKT optimal is carried as box, cocycle and zero gap at gauge 0.
- Admissions: `S0_lean_core_host` (DAG); named in the docstring: Int scaling of rational data; chosen carrier Fin m -> Int with explicit coboundary maps; chosen readout primalObjective; weights as stated in each fixture.
- Axioms seen: 7 none, 2 {propext}, 19 {Quot.sound, propext}.
- Mutations: 27 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review: First round REFUTED: `triSys_lower_bound` carried three sign hypotheses that its proof never used. The bound is now stated for all `Int` claims and non-negativity stays only where attainment at gauge 0 needs it (`triSys_value_at_zero`, with the countermodel `triSys_needs_nonneg`). Four minor points fixed with it (a fixture constructed here and not in the cited files, two conjuncts added to `triangle_300_same_witness`, nine mutants added, one over-reading of a countermodel). Second round VERIFIED; one wording point on the node text, fixed.
- Not carried:
  - mut two-clause fixture
  - priceMatches
  - LP strong duality (ExactSimplexSolver statement)
  - Python validator and Rust bridge
- Status: **VERIFIED**.

### B02: `WitnessedDifference.ObserverCoverage` (DER-151)

- File `fm/lean/Math/WitnessedDifference/ObserverCoverage.lean`, receipt `docs/wdp_observer_coverage_verification.json`, mutation test `tests/test_observer_coverage_mutations.py`. Copy share against the legacy text: 5.3%.
- Legacy sources: `LGGR@0b026fa:papers/140_observer_robust_control_of_obstruction_diagnostics/lean4/ObserverRobustControlCore.lean:coord_le_weightedNorm,observer_bounds_coordinate`; `LGGR@0b026fa:papers/140_observer_robust_control_of_obstruction_diagnostics/lean4/JointDetectorAdequacy.lean:bundle_relative_non_tearing,blind_transfer_admitted,adequate_bundle_rejects_transfer,transfer_detected_and_rejected,ceiling_bounds_each`; `LGGR@0b026fa:papers/140_observer_robust_control_of_obstruction_diagnostics/code/tests/test_coordinate_scope.py:test_exact_one_edge_counterexample_to_raw_coordinate_bound`; `PFP@8050c66:papers/non_pfp/008_observer_robust_control_of_obstruction_diagnostics/observer_control.md:Counterexample 4.2`.
- Layer `4_LOCAL_GLOBAL_AND_L1_GEOMETRY`, code `LGGR-OBSERVER-COVERAGE-BOUND-BLIND-MODE-COUNTERMODELS`. Edges in: DER-69 (extends_to), TFQ-0666 (extends_to), OWE-01 (requires_admission).
- Theorems carried: 20. Main statements: `bundle_relative_non_tearing`, `bundle_non_tearing_unit_bound`, `blind_transfer_admitted`, `adequate_bundle_rejects_transfer`, `max_bounds_each`, `quotient_residual_bounds_no_raw_coordinate`.
- Restated against the legacy:
  - Coordinates read with l[k]? and observers carry no name field.
  - The python-checked quotient-vs-raw claim is a theorem over Int for all t, with a supplied potential and no residual minimisation.
  - Bounds are stated for existence of a covering observer, as in the source.
  - The legacy Prop 4.3 statement left the weight untied; the conclusion here carries o.weights[k]? = some w.
  - The legacy ceiling_bounds_each is restated from the ceiling alone as max_bounds_each.
- Admissions: `S0_lean_core_host` (DAG); named in the docstring: Nat weights and Int cochains as lists (Int scaling of rational data); weighted norm truncates to the shorter list; raw weighted input norm, no quotient minimisation; declared 3-coordinate bundle with zero tolerances; hand-supplied one-edge incidence map and potential.
- Axioms seen: 1 none, 5 {propext}, 14 {Quot.sound, propext}.
- Mutations: 17 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review: First round REFUTED: the coordinate bound left the weight untied, exactly as the legacy Proposition 4.3 does, so it could be met with weight 1 for any bundle. The conclusion now carries `o.weights[k]? = some w`. Second finding (major): the admissibility half of the legacy `ceiling_bounds_each` hypothesis was unused; restated as `max_bounds_each`. `blindBundle_bound_fails` added. Second round VERIFIED; one docstring omission, fixed.
- Not carried:
  - covered-transfer-and-drift prose (documentation)
  - LP observer and floats
  - SemiringTransport dependency (not needed)
- Status: **VERIFIED**.

### B03: `WitnessedDifference.AdaptiveQueryBudget` (DER-152)

- File `fm/lean/Math/WitnessedDifference/AdaptiveQueryBudget.lean`, receipt `docs/wdp_adaptive_query_budget_verification.json`, mutation test `tests/test_adaptive_query_budget_mutations.py`. Copy share against the legacy text: 10.0%.
- Legacy sources: `CW@15df75f:papers/001_contextual_prediction_and_self_certification/lean4/QueryBudget.lean:possible_iff_bounded_plan`; `CW@15df75f:papers/001_contextual_prediction_and_self_certification/lean4/QueryBudget.lean:rejected_budget_excludes_plan`; `CW@15df75f:papers/001_contextual_prediction_and_self_certification/lean4/QueryBudget.lean:actual_world_retained`; `CW@15df75f:papers/001_contextual_prediction_and_self_certification/lean4/QueryBudget.lean:valid_reaches_checked_leaf`; `CW@15df75f:papers/001_contextual_prediction_and_self_certification/lean4/QueryBudget.lean:fixture_two_queries_suffice`; `CW@15df75f:papers/001_contextual_prediction_and_self_certification/lean4/QueryBudget.lean:fixture_one_query_insufficient`; `CW@15df75f:papers/001_contextual_prediction_and_self_certification/lean4/QueryBudget.lean:fixture_every_fixed_pair_collides`; `CW@15df75f:papers/001_contextual_prediction_and_self_certification/lean4/QueryBudget.lean:fixture_fixed_three_identify`; `CW@15df75f:papers/001_contextual_prediction_and_self_certification/lean4/QueryBudget.lean:fixture_no_allowed_query_refuses`; `CW@15df75f:papers/000_relational_reasoning_and_rsi_impossibility/code/tests/test_finite_limits.py:test_adaptive_two_queries_versus_fixed_three`.
- Layer `3_POST_SEAL_SEPARATION_AND_RETENTION`, code `CW-ADAPTIVE-QUERY-BUDGET-DEPTH-2-VERSUS-FIXED-3`. Edges in: DER-117 (extends_to), DER-26 (extends_to), OWE-01 (requires_admission).
- Theorems carried: 17. Main statements: `possible_iff_bounded_plan`, `rejected_budget_excludes_plan`, `leaf_sound`, `leaf_identifies`, `adaptive_minimum_two`, `fixed_panel_minimum_three`, `fixture_empty_allowed_refuses`.
- Restated against the legacy:
  - Lists replace Mathlib Finset; no decidable equality on worlds or queries is used.
  - fixture_no_allowed_query_refuses is the EMPTY allowed list at budget 4, named so here (verifier correction).
  - checked_leaf_error (real-valued) is replaced by leaf_sound for a supplied leaf property; informative_branch_card_lt is not carried.
  - The fixed-panel minimum is stated for every list of at most two declared queries, not only ordered pairs.
- Admissions: `S0_lean_core_host` (DAG); named in the docstring: fixtureObserve default-else: queries >= 2 alias query 2; the a < 3 bounds only scope the theorems; chosen carrier (Nat worlds 0..3, queries 0..2 in the fixture); Boolean deterministic non-destructive queries; done predicate supplied (length at most 1 in the fixture); beliefs as lists.
- Axioms seen: 7 none, 3 {propext}, 7 {Quot.sound, propext}.
- Mutations: 21 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review: First round VERIFIED: every hypothesis deleted from a general theorem gives a false statement, and both minima are stated with attainment over the declared class. Five wording points, fixed.
- Not carried:
  - tolerance and the Python optimal_queries optimizer
  - unavailable-query refusal check (REFERENCE)
  - real-valued checked_leaf_error
  - informative_branch_card_lt
- Status: **VERIFIED**.

### B04: `WitnessedDifference.FiberMinimaxAcceptor` (DER-153)

- File `fm/lean/Math/WitnessedDifference/FiberMinimaxAcceptor.lean`, receipt `docs/wdp_fiber_minimax_acceptor_verification.json`, mutation test `tests/test_fiber_minimax_acceptor_mutations.py`. Copy share against the legacy text: 1.7%.
- Legacy sources: `CW@15df75f:papers/001_contextual_prediction_and_self_certification/lean4/MindContracts.lean:whole_fiber_sound,whole_fiber_maximal`; `CW@15df75f:papers/001_contextual_prediction_and_self_certification/lean4/EmbeddedQuantitative.lean:midpoint_error,fiber_pair_lower_bound,midpoint_decoder_attains,attained_fiber_minimax`; `CW@15df75f:papers/000_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean:fiber_soundness_is_maximal`; `CW@15df75f:papers/003_bell_positive_extensions_and_projection_residuals/lean4/Bell/Observer.lean:refinement_cannot_increase_minimax,recursion_error_floor`; `LGGR@0b026fa:lean4/LggrVII.lean:verdict_ceiling_on_collision`; `LGGR@0b026fa:lean4/LggrVIII.lean:streaming_verdict_ceiling,single_colliding_pair_error_lower_bound,disjoint_colliding_pairs_additive_error_lower_bound,streaming_observer_fiber_minimax_monotonicity,collision_monotonicity`.
- Layer `3_FINITE_OBSTRUCTION_AND_GAUGE`, code `CW-LGGR-FIBER-MINIMAX-GREATEST-SOUND-ACCEPTOR-K-PAIR-FLOOR`. Edges in: TFQ-0660 (derives), TFQ-0626 (extends_to), DER-118 (extends_to), OWE-01 (requires_admission).
- Theorems carried: 35. Main statements: `sound_iff_le_wholeFiber`, `pointwise_correct_strictly_larger`, `verdict_ceiling`, `hitCount_eq_length`, `distinct_error_states`, `shared_state_countermodel`, `pair_floor`, `attained_fiber_minimax`, `recursion_pair_floor`.
- Restated against the legacy:
  - Real-valued legacy midpoint results become Int targets with decoder values read at scale 2.
  - The unused disjointness hypothesis of the legacy two-pair theorem is dropped from the hit count and used only for the distinct-state count, with a countermodel.
  - Two pairs become a list of k pairs.
  - Only deterministic recursion over finite list histories is carried; the randomized floor is not.
  - The minimax lower half is applied from ComponentReports.fiber_diameter_le, not re-derived.
  - refinement_cannot_increase_minimax (minimax values) is carried as transfer of decoder error profiles, with no infimum.
  - attained_fiber_minimax is per fibre, given an attaining pair, not one global radius; no minimum over all decoders is computed.
  - The legacy spread >= 0 conjunct of the streaming monotonicity is dropped.
- Admissions: `S0_lean_core_host` (DAG); named in the docstring: DecidableEq on the verdict type; Decidable (Collision p q) instance (collision_of_not_fiber_constant); report-only evaluator as agreement on equal reports; correctness predicate supplied; fibre bounds supplied; attaining pair supplied; factoring map supplied; Int scaling of rational data (decoder read at scale 2); finite lists for pairs, traces and histories.
- Axioms seen: 18 none, 17 {Quot.sound, propext}.
- Mutations: 24 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review: First round REFUTED: the docstring said that no decidability assumption is made while `collision_of_not_fiber_constant` takes a `Decidable (Collision p q)` instance; the instance is now a listed admission. A 41-character revision hash was corrected, three restatements were added to the lists, and seven mutants were added. Second round VERIFIED.
- Not carried:
  - randomized decoders and randomized recursion
  - infimum over all decoders on a finite history set equals half the maximal width
  - Python fixture with radius 31/2 (check slice)
  - LggrVII two-point minimax (duplicates fiber_diameter_le)
- Status: **VERIFIED**.

### B05: `ReportGroundedImprovement` (DER-154)

- File `fm/lean/Math/Order/ReportGroundedImprovement.lean`, receipt `docs/report_grounded_improvement_verification.json`, mutation test `tests/test_report_grounded_improvement_mutations.py`. Copy share against the legacy text: 1.9%.
- Legacy sources: `CW@15df75f:papers/000_relational_reasoning_and_rsi_impossibility/lean4/RelationalRsiNoGo.lean:lemma1c_goodhart_metric_collapse_on_collision`; `CW@15df75f:papers/000_relational_reasoning_and_rsi_impossibility/lean4/RelationalRsiNoGo.lean:RsiTrajectory.dom_of_lt`; `CW@15df75f:papers/000_relational_reasoning_and_rsi_impossibility/lean4/RelationalRsiNoGo.lean:rsi_impossible`; `CW@15df75f:papers/000_relational_reasoning_and_rsi_impossibility/lean4/RelationalRsiNoGo.lean:admissible_rsi_pairwise_report_ne`; `CW@15df75f:papers/000_relational_reasoning_and_rsi_impossibility/lean4/ReviewCountermodels.lean:growing_trajectory_is_not_report_grounded`; `CW@15df75f:papers/research/source_repo_support/quantum_relational_rsi/OmegaQuantumRelationalRsi/Core.lean:report_collision_horizon`; `CW@15df75f:papers/research/source_repo_support/quantum_relational_rsi/OmegaQuantumRelationalRsi/Core.lean:quantum_rsi_bounded_horizon`.
- Layer `3_POST_SEAL_SEPARATION_AND_RETENTION`, code `CW-REPORT-GROUNDED-IMPROVEMENT-CHARGED-HORIZON`. Edges in: DER-26 (derives), OWE-01 (requires_admission).
- Theorems carried: 14. Main statements: `chain_dominates`, `report_collision`, `finite_carrier_bound`, `finite_carrier_bound_sharp`, `budget_horizon`, `charged_horizon`, `charged_horizon_sharp`, `grounding_necessary`.
- Restated against the legacy:
  - Finite-prefix form replaces the legacy infinite trajectory over a DecidableEq carrier list.
  - The legacy bound k <= card is not sharp; the sharp form k < n is carried and its sharpness is shown.
  - Every improvement is charged directly to the budget (no purification predicate); the budget part is k <= B 0; the monotone-budget hypothesis belongs to the omitted lift_budget lemmas.
  - The charged horizon is a fresh core-only statement; the source text is unelaborated Mathlib.
- Admissions: `S0_lean_core_host` (DAG); named in the docstring: State type, strict dominance and report map supplied; Report-grounding of dominance as hypothesis; Charging of improvements to a Nat budget as hypothesis; Report carrier {0..n-1} in Nat (chosen readout).
- Axioms seen: 14 {Quot.sound, propext}.
- Mutations: 16 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review: First round REFUTED: `charged_horizon_sharp` carried two hypotheses it did not use; they are removed and the remaining one is needed in full. Four minor points fixed. Second round VERIFIED; a misattribution in the left-out list and three weak mutants were then fixed.
- Not carried:
  - Purification-event count (lift_budget_invariant, lift_budget_exhaustion): reference result
  - NodupL lemma: duplicate of pigeonhole_inj_le
  - Finite alphabet is not finite history: prose only
  - succ_is_structurally_aligned: alignment countermodel for RelationallyAligned, not carried; grounding_necessary corresponds to growing_trajectory_is_not_report_grounded
- Status: **VERIFIED**.

### B06: `WitnessedDifference.SignedGraphBalance` (DER-155)

- File `fm/lean/Math/WitnessedDifference/SignedGraphBalance.lean`, receipt `docs/wdp_signed_graph_balance_verification.json`, mutation test `tests/test_signed_graph_balance_mutations.py`. Copy share against the legacy text: 0.0%.
- Legacy sources: `PFP@8050c66:papers/pfp/002_pfp_signed_presentations_and_search_frontier/paper.md:Sec 2`; `PFP@8050c66:papers/pfp/002_pfp_signed_presentations_and_search_frontier/code/tests/test_manuscript_examples.py:test_all_positive_triangle_and_odd_self_loop_are_obstructions`; `PFP@8050c66:papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/aggregate_recreated_run/original_recovery_v1/final_v4/source_files/research/mssn_sn_tower/demos/demo_2/sign_switching.py:classify_sign_gauge`; `PFP@8050c66:papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/aggregate_recreated_run/original_recovery_v1/final_v4/source_files/research/mssn_sn_tower/demos/demo_2/test_run_demo2_r1.py`; `PFP@8050c66:workflows/dag/workflow_dag.json:WF9.math`; `PFP@8050c66:workflows/wf18_dossier_replay_campaign/pilots/pilot_0000188/misc/source/claim.md:1`.
- Layer `3_FINITE_OBSTRUCTION_AND_GAUGE`, code `PFP-SIGNED-GRAPH-BALANCE-CYCLE-PARITY-F2-TRIANGLE-MINIMUM`. Edges in: DER-13 (extends_to), TFQ-0588 (extends_to), TFQ-0627 (extends_to), DER-64 (extends_to), OWE-01 (requires_admission).
- Theorems carried: 43. Main statements: `gauge_walk_parity`, `odd_closed_walk_no_gauge`, `gauge_or_odd_closed_walk`, `gauge_iff_even_closed`, `cycle_parity_iff`, `cycle_gauge_iff_xor`, `tri_residual_ge_one`, `tri_minimiser_count`, `tfi_identity_gauge`.
- Restated against the legacy:
  - classify_sign_gauge (BFS, simple cycle) becomes the statement gauge_or_odd_closed_walk with supplied root paths and a not-necessarily-simple odd closed walk.
  - WF9 cycle iff is stated for every label list, no n >= 1 hypothesis needed; the minimal-repair argmin is not carried.
  - The F2 minimiser count 6 of 8 is decided; the two constant assignments have weight 3.
  - The TFI table is carried on Int scaled by 2; the 16-entry assertion is replaced by symmetry, off-diagonal sign and the identity gauge on labels [H_ij > 0].
  - The iff gauge_iff_even_closed is under RootPaths, which supplies a root and walks for every component; it is not a construction of those walks.
- Admissions: `S0_lean_core_host` (DAG); named in the docstring: Bool carrier, Nat vertices, finite edge lists; RootPaths: supplied root map and root walks per component (no spanning-forest construction, no connectivity proof); DecidableEq on edge and step records; chosen readout: (i+1) mod n, right-fold xor, Int scaling by 2 of the TFI table.
- Axioms seen: 11 none, 12 {propext}, 20 {Quot.sound, propext}.
- Mutations: 20 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review: First round REFUTED: the text credited `gauge_or_odd_closed_walk` with more than it stated. Second round still REFUTED: `RootPaths` used one root, which forced a connected graph, so the iff said nothing about disconnected graphs. `RootPaths` now takes a root map that is constant along edges plus a walk from each root, `single_root_never` shows that one root cannot serve two components, and the text says that the walks are supplied and not constructed. Third round VERIFIED.
- Not carried:
  - frustration index and minimal repair argmin
  - spanning-forest construction and connectivity
  - general gauge-or-odd-cycle algorithm
  - WF18 triangle (duplicate of FoundationalBridges.frustrated_spin_cycle_no_joint_assignment)
  - seven original controls of the TFI demo
- Status: **VERIFIED**.

### B07: `WitnessedDifference.InvolutionCancellation` (DER-156)

- File `fm/lean/Math/WitnessedDifference/InvolutionCancellation.lean`, receipt `docs/wdp_involution_cancellation_verification.json`, mutation test `tests/test_involution_cancellation_mutations.py`. Copy share against the legacy text: 0.0%.
- Legacy sources: `PFP@8050c66:papers/pfp/002_pfp_signed_presentations_and_search_frontier/paper.md:Sec 5`; `PFP@8050c66:papers/pfp/001_pfp_discrete_cochain_retraction_and_toy_involutions/lean4/InvolutionLaws.lean:pair_cancellation`; `PFP@8050c66:papers/pfp/001_pfp_discrete_cochain_retraction_and_toy_involutions/code/certificate_gate.py:verify_sign_free`; `PFP@8050c66:papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/aggregate_recreated_run/original_recovery_v1/final_v4/source_files/research/mssn_sn_tower/demos/demo_2/meron_witness.py:verify_meron_witness`; `PFP@8050c66:papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/aggregate_recreated_run/execution_machinery_affected_v4/aggregate_recreations.py:debate`.
- Layer `4_LOCAL_GLOBAL_AND_L1_GEOMETRY`, code `PFP-SIGN-REVERSING-INVOLUTION-CANCELLATION-SURVIVORS`. Edges in: DER-91 (extends_to), OWE-01 (requires_admission).
- Theorems carried: 25. Main statements: `sign_reversing_not_fixed`, `signed_sum_zero`, `signed_sum_survivors`, `pairing_gate_sound`, `pns_verified`, `pns_identity_refused`, `two_minus_one_minus_one_no_pairing`, `two_minus_one_minus_one_no_partial_certificate`.
- Restated against the legacy:
  - Fixed-point-freeness is derived from sign reversal with a two-valued sign and is not a hypothesis.
  - The legacy single-pair cancellation becomes a whole-sum statement over an arbitrary duplicate-free list.
  - Weights are Int, more general than the legacy Nat weights.
  - Survivor disjointness from the paired part is not needed for the sum identity and is not assumed.
  - The legacy Python gate becomes a decided Boolean check that also decides duplicate-freeness, with a soundness theorem.
- Admissions: `S0_lean_core_host` (DAG); named in the docstring: arbitrary duplicate-free List carrier with DecidableEq; sign set by construction (Bool read as +1/-1); pairing map and survivor list supplied; Int scaling of rational data.
- Axioms seen: 2 none, 6 {propext}, 17 {Quot.sound, propext}.
- Mutations: 21 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review: First round REFUTED: the text said that the Boolean gate alone gives a zero sum, but the gate did not check that the carrier list is duplicate-free. `pairingOk` now decides `L.Nodup` and `pairing_gate_sound` needs the gate only; `gate_needs_nodup_check` is the fixture. Three 'needs' fixtures did not state the other hypotheses and were restated; `two_minus_one_minus_one_no_partial_certificate` (all 27 maps, all 8 subsets) was added. Third round VERIFIED.
- Not carried:
  - The Python gate code and the search-frontier text of the paper.
  - Rational weights beyond Int scaling.
  - Construction of the involution (it is supplied).
  - The legacy negative_coverage check as a separate Boolean (it corresponds to the survivor hypothesis).
- Status: **VERIFIED**.

### B08: `WitnessedDifference.DetectorAdmissionLemmas` (DER-157)

- File `fm/lean/WitnessedDifference/DetectorAdmissionLemmas.lean`, receipt `docs/wdp_detector_admission_lemmas_verification.json`, mutation test `tests/test_detector_admission_lemmas_mutations.py`. Copy share against the legacy text: 4.6%.
- Legacy sources: `PFP@8050c66:education/004_oepfp/lean4/ThymusScreening.lean:sound_all_iff,never_rejects_all_iff,both_all_iff,self_panel_soundness,control_not_sound`; `PFP@8050c66:papers/pfp/003_pfp_host_admitted_failure_detectors/paper.md:A.1-A.5`; `PFP@8050c66:papers/pfp/publication/author_review_2026_10_23/003/code/detector_lemmas.py:gate,hill_activates,sum_threshold_activates,sound_for_every_panel,rejects_no_harmless_rule,minimum_contributors`; `PFP@8050c66:wiki/EIS-Two-Signal-Gate.md`; `PFP@8050c66:eis/domain/danger_gate.py:1-16,111-173`.
- Layer `6_WDP_CANONICAL_REPLAY_AND_BRIDGE`, code `PFP-DETECTOR-ADMISSION-LEMMAS-A-B-C`. Edges in: DER-41 (extends_to), DER-01 (extends_to), OWE-01 (requires_admission).
- Theorems carried: 42. Main statements: `sound_all_iff`, `never_rejects_all_iff`, `both_all_iff`, `tables_differ_iff`, `lemma_a_reach_current`, `lemma_a_reach_baseline`, `hill_iff_difference`, `hill_half_iff`, `hill_half_bounded_count`.
- Restated against the legacy:
  - Both the Paper 003 A.1 table (superseded baseline) and the current gate are defined and their difference is located exactly.
  - Lemma A part 2 is carried for the baseline as stated and, for the current table, with the low or medium restriction dropped.
  - The bare statement that the decision depends on m alone is replaced by the explicit function of m with reachability iffs.
  - Lemma B is cleared-denominator natural-number form for integer n >= 1, not the real-valued inequality.
  - Signal 2 is Option Severity (five values), carried for every function on Nat, not the 13-value enumeration.
  - The bounded-sensor count is over positive entries and is a lower bound with attainment at t = 1/2; for other thresholds only the sum bound T <= posCount * u is carried.
- Admissions: `S0_lean_core_host` (DAG); named in the docstring: Bool-valued screened and executed predicates supplied; panels as lists; supplied four-value severity scale, Signal 2 as Option Severity; match count as Nat; Nat scaling of thresholds p/q (q > 0 intended; q = 0 admitted by the statements); natural exponent n >= 1 only.
- Axioms seen: 22 none, 6 {propext}, 14 {Quot.sound, propext}.
- Mutations: 35 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review: First and second rounds PLAUSIBLE: part 3 of the legacy Lemma B (the bounded-sensor count) had been dropped without being listed, and when added it counted list length, which zero padding defeats. It is now carried over positive entries (`posCount`) with a lower bound for every capped list and attainment at t = 1/2. Third round VERIFIED. Three minor points were fixed afterwards: an unused hypothesis dropped from `hill_half_count_attained`, the ceiling form added as `hill_half_count_minimum` (statement checked by the lead, not by the reviewer), one stale list entry.
- Not carried:
  - Exponent 5/2 and every non-integer exponent (prose claim)
  - Real-valued Hill threshold K (t/(1-t))^(1/n)
  - Signal 2 independence check, danger-kind registry, producer whitelist
  - Python enumerations (28,561 functions; 4,096 predicate pairs)
  - Lemma B part 2 second half ((n,K,t) gate equals (1,theta*,1/2) gate; needs roots)
  - Exact ceiling form ceil(theta*/u) of the bounded-sensor count for t != 1/2 (T <= posCount * u and attainment at t = 1/2 are carried)
- Status: **VERIFIED**.

### B09: `WitnessedDifference.KernelJoin` (DER-158)

- File `fm/lean/Math/WitnessedDifference/KernelJoin.lean`, receipt `docs/wdp_kernel_join_verification.json`, mutation test `tests/test_kernel_join_mutations.py`. Copy share against the legacy text: 3.4%.
- Legacy sources: `CW@15df75f:papers/007_mathematics_without_a_human_container/lean/ObserverBridge.lean:commonInvariant_const_on_join`; `CW@15df75f:papers/007_mathematics_without_a_human_container/lean/ObserverBridge.lean:joinQuot_common`; `CW@15df75f:papers/007_mathematics_without_a_human_container/lean/ObserverBridge.lean:nontrivial_common_of_join_not_total`; `CW@15df75f:papers/007_mathematics_without_a_human_container/lean/ObserverBridge.lean:no_nontrivial_common_of_join_total`; `CW@15df75f:papers/007_mathematics_without_a_human_container/lean/ObserverBridge.lean:fin3_no_common_invariant`; `CW@15df75f:papers/007_mathematics_without_a_human_container/lean/ObserverBridge.lean:bool_nonconstant_same_kernel`; `CW@15df75f:papers/007_mathematics_without_a_human_container/lean/ObserverBridge.lean:aligned_channel_repairs`; `CW@15df75f:papers/007_mathematics_without_a_human_container/lean/ObserverBridge.lean:misaligned_channel_fails`; `CW@15df75f:papers/007_mathematics_without_a_human_container/lean/ObserverBridge.lean:kerLE_not_decidable_from_A_alone`; `CW@15df75f:papers/007_mathematics_without_a_human_container/lean/ObserverBridge.lean:kerLE_not_decidable_misaligned`; `CW@15df75f:papers/007_mathematics_without_a_human_container/lean/ObserverBridge.lean:aligned_decides_pos`.
- Layer `5_INTERNAL_METATHEORY`, code `CW-KERNEL-JOIN-COMMON-INVARIANT-ALIGNMENT`. Edges in: TFQ-0553 (derives), DER-11 (extends_to), OWE-01 (requires_admission).
- Theorems carried: 20. Main statements: `join_is_least_upper_bound`, `common_invariant_const_on_join`, `nonconstant_common_iff_join_not_total`, `fin3_common_invariant_constant`, `fin4_misaligned_pair_fails`, `kernel_le_not_identifiable_from_left_alone`, `kernel_le_not_identifiable_misaligned`, `kernel_le_decided_aligned`.
- Restated against the legacy:
  - Common invariants are observers under ObserverResolution.KernelLe instead of maps with a second KerLE.
  - Join has refl, symm, trans constructors; legacy derives symmetry in a where block.
  - The legacy gives the two directions as separate theorems and cites universes; here they are one iff on observers.
  - The quotient is also shown to be the least upper bound of O and P in the kernel order.
  - The aligned decision is a Bool function agreeing with KernelLe for all Fin 3 Bool readouts, not two instances.
  - An aligned control is added to the Fin 4 misalignment fixture.
  - Fin 3 readouts are local (classes {0,1}|{2}, {0}|{1,2}); OccurrenceLadder mergeA/mergeB are the same up to relabelling but are not imported.
  - Carrier and report types are in Type (legacy is universe-polymorphic); this restriction, inherited from ObserverResolution.Observer, is what allows the single iff.
- Admissions: `S0_lean_core_host` (DAG); named in the docstring: observers as report maps on a fixed carrier; carriers Fin 3, Fin 4, Bool; chosen partitions and Bool readouts; occurrence alignment supplied; tau surjective; propext and Quot.sound (quotient).
- Axioms seen: 4 none, 10 {propext}, 1 {Quot.sound}, 5 {Quot.sound, propext}.
- Mutations: 14 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review: First round VERIFIED: every hypothesis of every main theorem is needed (each deletion is refuted by a Lean countermodel) and the reconstruction is stronger than the legacy in the places listed under Restated. Four textual points, one of them a malformed revision hash, fixed.
- Not carried:
  - Factorization obstruction, translation and parity/half mutual-loss theorems of the same legacy file
  - code/obs_factor.py check
  - aligned_decides_neg as a separate theorem (covered by r3A_not_le_r3B)
- Status: **VERIFIED**.

### B10: `WitnessedDifference.AnnulusRepairMinimum` (DER-159)

- File `fm/lean/Math/WitnessedDifference/AnnulusRepairMinimum.lean`, receipt `docs/wdp_annulus_repair_minimum_verification.json`, mutation test `tests/test_annulus_repair_minimum_mutations.py`. Copy share against the legacy text: 0.0%.
- Legacy sources: `CW@15df75f:papers/000_relational_reasoning_and_rsi_impossibility/code/tests/test_review_regressions.py:test_closed_nonexact_annulus_has_certified_cost_nine`; `CW@15df75f:papers/000_relational_reasoning_and_rsi_impossibility/code/exact_dual_witness_solver.py:verify_exact_l1_repair`.
- Layer `3_FINITE_OBSTRUCTION_AND_GAUGE`, code `WDP-ANNULUS-REPAIR-MINIMUM`. Edges in: DER-51 (derives), DER-50 (extends_to), DER-55 (extends_to), OWE-01 (requires_admission).
- Theorems carried: 20. Main statements: `delta_closed`, `circulation_delta`, `delta_not_exact`, `dual_annihilates`, `residual_lower_bound`, `residual_minimum`, `residual_minimum_value`, `scaled_dual_leaves_box`.
- Restated against the legacy:
  - Minimum is over Int potentials, not rational ones.
  - Closure is a decided face-by-face statement on the declared complex.
  - Solver replay verify_exact_l1_repair is not re-derived; only the weak-duality instance is carried.
- Admissions: `S0_lean_core_host` (DAG); named in the docstring: declared complex and cochain; unit edge weights; Int potentials only (not rational); supplied dual and primal, not searched.
- Axioms seen: 4 none, 6 {propext}, 10 {Quot.sound, propext}.
- Mutations: 18 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review: First round PLAUSIBLE: a sentence said that the perturbed-dual fixture shows annihilation is needed, but the fixture shows infeasibility only. `nonannihilating_dual_overshoots` now backs the necessity sentence, and `residual_at_zero` states that the zero potential also attains 9. Second round VERIFIED; one remark was then turned into the theorem `box_pairing_le_nine`.
- Not carried:
  - floating-point candidate search
  - exact rational replay
  - rational or real potential optimum
- Status: **VERIFIED**.

### B11: `WitnessedDifference.RecordDetermination` (DER-160)

- File `fm/lean/Math/WitnessedDifference/RecordDetermination.lean`, receipt `docs/wdp_record_determination_verification.json`, mutation test `tests/test_record_determination_mutations.py`. Copy share against the legacy text: 0.0%.
- Legacy sources: `CW@15df75f:papers/000_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean:determined_is_true,positive_introspection,own_record_is_determined,refinement_preserves_determination,fiber_soundness_is_maximal`.
- Layer `6_WDP_CANONICAL_CHAPTER`, code `CW-RECORD-RELATIVE-DETERMINATION-OPERATOR`. Edges in: DER-118 (derives), DER-52 (extends_to), DER-05 (extends_to), OWE-01 (requires_admission).
- Theorems carried: 15. Main statements: `determined_eq_allAlong`, `determined_factive`, `determined_positive_introspection`, `own_record_determined`, `determined_refinement`, `refinement_of_preservation`, `gate_sound_determined`.
- Restated against the legacy:
  - Types are universe-polymorphic instead of Type.
  - The gate statement is derived from allAlong_maximal rather than re-derived.
  - The converse refinement_of_preservation is added; it is true, and strictness of the forward direction is the fixture finer_determines_more.
- Admissions: `S0_lean_core_host` (DAG); named in the docstring: record map and propositions supplied; no procedure to enumerate a fiber; Prop-valued, no decidability.
- Axioms seen: 15 none.
- Mutations: 16 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review: First round VERIFIED with points that changed two statements: an 'iff' that was a definitional unfolding is now the equation `determined_eq_allAlong`, and the gate statement gained its maximality half (`gate_sound_greatest`). Four weak mutants were replaced. Second round VERIFIED.
- Not carried:
  - none
- Status: **VERIFIED**.

### B12: `WitnessedDifference.WdpBatch2` (existing node TFQ-0549)

- File `fm/lean/Math/WitnessedDifference/WdpBatch2.lean` (CRLF kept), receipt `docs/wdp_batch2_verification.json` (regenerated). Correction note: `research/reviews/2026-11-10-wdpbatch2-rp2-docstring-correction.md`.
- Legacy source cited: `PFP@8050c66:workflows/tasks/certified_challenges/c019_h2_obstruction_extension/CHALLENGE.md` (section 3, mode Z), case `judge_packet/cases/base_z_rp2_obstructed_01.json`.
- Changed: the docstring of `rp2_delta1_double_right_inverse` (statement unchanged) and one new theorem, `rp2_single_triangle_not_integer_coboundary`. The 26 earlier statements are unchanged.
- The new theorem, for every `h : Fin 15 -> Int`: the sum over the ten triangles of `(delta^1 h)(t)` computed from `rp2Delta1Table` equals `rp2TotalBoundary h`, and `delta^1 h` is not the single-triangle indicator. With column 0 of the decided identity, twice the indicator is an integer coboundary and the indicator is not.
- Admissions: the 10 x 15 table is supplied data; that it is the coboundary matrix of a triangulation of `RP^2` is by construction and is not a theorem; `H^2(RP^2; Int) = Z/2` is the standard value and is not derived.
- Axioms seen: the new theorem depends on `propext` and `Quot.sound`; module total 3 none, 4 {propext}, 1 {Quot.sound}, 19 {Quot.sound, propext}.
- Mutations: none; the existing module has no statement-mutation test and the slice does not add one.
- Node TFQ-0549: statement rewritten around the correction, both theorem lists gain the new name. No status, bucket or edge changed.
- Review: First round VERIFIED: the reviewer confirmed that `R` is integral, that `table * R = 2 * I_10`, that the column sums are twice the coefficients of `rp2TotalBoundary`, and by its own Smith normal form computation that the table has invariant factors 1 (nine times) and 2. Two wording points applied (the value `Z/2` is marked as standard and not derived; the identification with `RP^2` is by construction of the data).
- Status: **VERIFIED**.

### B13: `WitnessedDifference.TseitinParity` (DER-161)

- File `fm/lean/Math/WitnessedDifference/TseitinParity.lean`, receipt `docs/wdp_tseitin_parity_verification.json`, mutation test `tests/test_tseitin_parity_mutations.py`. Copy share against the legacy text: 0.0%.
- Legacy sources: `PFP@8050c66:workflows/tasks/certified_challenges/c042_sat_with_drat_certificates/judge_packet/cases/c042_base_25.json:c042_base_25 to c042_base_32 (tseitin)`.
- Layer `3_FINITE_OBSTRUCTION_AND_GAUGE`, code `WDP-TSEITIN-HANDSHAKE-PARITY`. Edges in: DER-116 (derives), TFQ-0622 (extends_to), OWE-01 (requires_admission).
- Theorems carried: 25. Main statements: `incidence_allEven`, `handshake_total_even`, `handshake_xor`, `tseitin_odd_unsat`, `tseitin_c3_odd_unsat`, `tseitin_c5_even_sat`, `disconnected_even_unsat`.
- Restated against the legacy:
  - Only odd total charge implies unsatisfiable is carried (no connectivity needed); the legacy CHALLENGE.md/TASK.md claim is UNSAT iff odd charge on connected graphs and the converse is not derived.
  - SAT/DRAT checking is replaced by explicit witnesses (even cases) and the general theorem (odd cases).
  - The legacy limits (connected, degree at most 4, at most 60 vertices) are dropped for the forward direction; multi-edges and self-loops are covered.
  - Endpoint well-formedness is an explicit hypothesis, shown necessary by out_of_range_edge_sat.
- Admissions: `S0_lean_core_host` (DAG); named in the docstring: chosen carrier (Nat vertices, Nat-pair edges, Nat to Bool assignments); F2 charges as Bool; vertex constraint read as parity of the sum of incident 0/1 edge values; well-formed endpoints (all below n); DecidableEq on Nat.
- Axioms seen: 7 {propext}, 18 {Quot.sound, propext}.
- Mutations: 19 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review: First round VERIFIED: each hypothesis is needed, with Lean counterexamples for well-formedness and for the odd-charge hypothesis. Three minor points fixed: the legacy claim is now described from CHALLENGE.md and TASK.md, an admission that could not be located in the legacy was removed, five mutants were added.
- Not carried:
  - converse: even total charge on a connected graph is satisfiable (legacy specification, not derived)
  - connectivity is not encoded
  - DRAT certificates
  - cases outside 25-32
- Status: **VERIFIED**.

### B14: `scripts/check_l1_cochain_classifier.py`

- Script `scripts/check_l1_cochain_classifier.py`, unit tests `tests/test_l1_cochain_classifier.py` (39 tests). Python standard library only, exact `Fraction` arithmetic, no Lean and no receipt. Copy share against the legacy text: 1.1%.
- Attached as `python_checks` of TFQ-0544; no new node.
- Valid controls (17): `triangle_unfilled_closed_nonexact`, `triangle_filled_closure_failure`, `triangle_missing_D1_no_h1_claim`, `exact_cochain_with_potential`, `rational_not_integral (D0=[[2]], h=[1])`, `triangle_certificate_optimum_1`, `square_certificate_optimum_3`, `square_unfilled_closed_nonexact`, `triangle_search_half_grid`, `square_search_integer_box`, `fractional_weights_exact`, `exact_repair_zero_optimum`, `row_swap_needed`, `k9_tied_weights_certificate_optimum_61_12`, `torus6_certificate_optimum_29_20`, `k9_no_2cells_closed_nonexact`, `torus6_no_2cells_closed_nonexact`.
- Refusal controls (19): `wrong_annihilator`, `dual_entry_outside_box`, `nonmatching_primal_gives_nonrepairable_not_optimal`, `zero_bound_not_nonrepairable`, `negative_bound_not_nonrepairable`, `zero_weight`, `negative_weight`, `float_in_dual`, `float_in_cochain`, `float_in_boundary_matrix`, `D1_not_annihilating_D0`, `forged_potential`, `zero_weight_with_zero_dual`, `short_dual_vector (SHAPE)`, `ragged_D0 (SHAPE)`, `string_entry (BAD_ENTRY)`, `torus6_zero_potential_not_optimal (NONREPAIRABLE, primal 8/5 against bound 29/20)`, `k9_dual_one_entry_moved_in_box (NOT_ANNIHILATOR)`, `torus6_dual_doubled (DUAL_OUT_OF_BOX)`.
- Restated against the legacy:
  - Everything is over the rationals (Fraction); the Lean theorems (Obstruction.lean) are on Int; passing from rational data to Int by a common denominator is a scaling argument that is not formalised.
  - Legacy LOWER_BOUND_VERIFIED is split into NONREPAIRABLE (bound > 0) and LOWER_BOUND_ONLY (bound <= 0).
  - Legacy classify_cochain labels non-exact h NONREPAIRABLE when D1 is None; here NONEXACT_NO_H1_CLAIM, and NONREPAIRABLE is only a certificate status.
  - Invalid certificates raise a typed Refused instead of the legacy status INVALID_CERTIFICATE.
  - Strings such as '1/3' are refused (BAD_ENTRY); the legacy accepts them. An empty D0 is accepted (vacuous); the legacy rejects an empty D.
  - A supplied D1 is checked for D1 D0 = 0 first on every branch, so a non-complex D1 is refused even when h is exact.
  - Exact solve sets free variables to 0, so the returned potential is one representative.
  - Unfilled triangle is D1 with zero rows; missing D1 (None) makes no H1 claim.
  - K9 (three tied weight values) and the 6x6 torus grid are rebuilt from the legacy instance formulas. Their certificates are supplied literals, found once with Omega's exact solver (wdp.obstruction.exact_quotient_l1) and accepted only through verify_l1_certificate; the script itself searches for nothing.
  - The optima 61/12 (K9) and 29/20 (torus) stand in the legacy receipt receipts/higher_genus_l1_benchmark.json. The legacy tests of these two instances assert the edge and cycle counts, the status OPTIMALITY_VERIFIED, a zero duality gap, a positive optimum and a time limit, not the value.
- Review: First round VERIFIED: 15 forged certificates, none accepted wrongly; the square optimum 3 was confirmed by an independent method. Seven minor points fixed (a control for the shape refusal, a sharper zero-weight control, three legacy tests rebuilt, four wording points). The K9 and 6 x 6 torus fixtures were added by the lead after this round, because the plan's unit goal names them. Second round (the same reviewer, on the additions) VERIFIED: it rebuilt both instances from the legacy formulas (edge order, orientation, weights and values agree), recomputed both optima with its own exact negative-cycle-cancelling code (61/12 and 29/20), confirmed that each new control is accepted once the check it names is disabled, and got no wrong acceptance from 8 new forgeries and 3000 random perturbations of the torus dual. Three minor points fixed (the solver test is described as a cross-check against the solver that produced the literals and now fails on an import error; the list of what the legacy tests assert is completed; one note).
- Not carried:
  - the third legacy benchmark instance (dense spine with chords, receipt value 25/4)
  - legacy receipt JSON files and their hashes
  - any solver that searches for certificates
  - legacy tests budget_differences, underdetermined/inconsistent systems, float-and-boolean rejection beyond float/bool controls here
- Status: **VERIFIED** as a finite computation; it is evidence for the node it is attached to, not a theorem.

### B15: `scripts/check_cycle_balance_phi1.py`

- Script `scripts/check_cycle_balance_phi1.py`, unit tests `tests/test_cycle_balance_phi1.py` (42 tests). Python standard library only, exact `Fraction` arithmetic, no Lean and no receipt. Copy share against the legacy text: 1.9%.
- Attached as `python_checks` of TFQ-0549; no new node.
- Valid controls (15): `k0_chord_square_free_obstruction`, `k0_chord_square_boundary`, `k0_attach_f1_balanced`, `moore_space_torsion`, `rp2_torsion`, `snf_random_matrices`, `retract_01_tree_clean`, `retract_02_triangle_clean`, `retract_03_triangle_poisoned`, `retract_04_diamond_clean`, `retract_05_diamond_entangled_poisoned`, `retract_06_k4_rank3_poisoned`, `mixed_free_and_torsion_prefers_free`, `phi1_degenerate_uncertified`, `phi1_rank_zero`.
- Refusal controls (20): `d1_d2_nonzero`, `z_not_a_cycle`, `forged_preimage`, `forged_cocycle_row`, `cocycle_row_does_not_separate`, `forged_dual_outside_box`, `forged_dual_not_annihilated`, `forged_dual_wrong_value`, `dual_below_optimum_zero_gap`, `active_set_cap_exceeded`, `active_set_default_cap_exceeded`, `float_in_z`, `float_in_d1`, `float_in_phi1`, `snf_not_unimodular`, `snf_wrong_product`, `snf_not_diagonal`, `snf_negative_entry`, `snf_broken_chain`, `dual_float_value`.
- Restated against the legacy:
  - Phi1 is reconstructed from its description: the legacy compute_phi1 raises NameError at the pinned revision and never ran.
  - The cocycle row is re-checked against d2 and z by the script; the legacy took it from U unchecked.
  - Obstruction witness carries a modulus: 0 for a free row (Lean statement WitnessedDifference.GuardedChainTransport.Cochain.nonzero_pairing_not_boundary), d_i>1 for a torsion row (checked here only, no Lean statement).
  - Phi1 is reported UNCERTIFIED when no zero-gap dual is found; the dual search tries each optimal active set with residual signs, so a degenerate optimum could report UNCERTIFIED although it is optimal.
  - The own SNF is used, cross-checked against the education SNF on invariant factors of the RP^2 complex.
- Review: First round VERIFIED: 15 forged inputs, none accepted as a wrong verdict; invariant factors of the `RP^2` complex and one `Phi1` value recomputed independently. Seven minor points fixed (the degenerate-optimum limit is documented and has a fixture, a sharper cocycle-row control, five Smith normal form refusal controls, a free witness is preferred over a torsion one, a float value is refused, the rank-0 case no longer crashes).
- Not carried:
  - Static cell bounds (64/128/64) of the legacy.
  - Legacy YAML/JSON problem, candidate, verifier and receipt files are not loaded; the repository stores no verified receipt for the chord-square candidate.
  - check_top_cycle_pairing from the atlas is only cited, not used.
  - Legacy h1_free_rank, full torsion coefficient list, and the free witness reported next to a torsion one (kind names the preferred witness only).
- Status: **VERIFIED** as a finite computation; it is evidence for the node it is attached to, not a theorem.

### B16: `WitnessedDifference.EvaluatorGluingDefect` (DER-162)

- File `fm/lean/WitnessedDifference/EvaluatorGluingDefect.lean`, receipt `docs/wdp_evaluator_gluing_defect_verification.json`, mutation test `tests/test_evaluator_gluing_defect_mutations.py`. Copy share against the legacy text: 5.7%.
- Legacy sources: `LGGR@0b026fa:papers/010_lggr_i_evaluated_path_kernels/lean4/02_delta_partition.lean:exactly_one_defect_class, cancellation_not_pointwise_zero`; `LGGR@0b026fa:papers/010_lggr_i_evaluated_path_kernels/lean4/01_local_green_counterexample.lean:local_green_global_red_counterexample`; `LGGR@0b026fa:papers/010_lggr_i_evaluated_path_kernels/lean4/12_signed_defect_balance.lean:global_minus_local_count_eq_pgd_minus_ngd, zero_signed_delta_iff_ngd_pgd_counts_balance`; `LGGR@0b026fa:papers/010_lggr_i_evaluated_path_kernels/lean4/11_egd_decomposition.lean:egd_count_eq_ngd_plus_pgd`; `LGGR@0b026fa:papers/010_lggr_i_evaluated_path_kernels/lean4/14_defect_moment_reconstruction.lean:egd_plus_delta_eq_twice_pgd_count`; `LGGR@0b026fa:papers/010_lggr_i_evaluated_path_kernels/lean4/10_egd_zero_gate.lean:zero_mean_delta_does_not_force_zero_egd`; `LGGR@0b026fa:papers/010_lggr_i_evaluated_path_kernels/lean4/15_ngd_exposure_decomposition.lean:ngd_count_le_local_pass_count`; `LGGR@0b026fa:papers/010_lggr_i_evaluated_path_kernels/lean4/22_detector_adequacy.lean:global_failure_count_eq_ngd_add_lrgr, ngd_strictly_below_global_failure_iff_lrgr_positive`; `LGGR@0b026fa:papers/010_lggr_i_evaluated_path_kernels/lean4/07_dashboard_insufficiency.lean:local_pass_count_does_not_determine_global_pass_count`; `LGGR@0b026fa:papers/010_lggr_i_evaluated_path_kernels/lean4/13_two_rate_dashboard_insufficiency.lean:pass_rates_do_not_determine_defect_partition`; `LGGR@0b026fa:papers/010_lggr_i_evaluated_path_kernels/lean4/16_diagnostic_quotient_sufficiency.lean:defect_packet_factors_through_diagnostic_dashboard_quotient`; `LGGR@0b026fa:papers/010_lggr_i_evaluated_path_kernels/lean4/18_defect_packet_one_bit_reconstruction.lean:defect_packet_plus_local_determines_global`; `LGGR@0b026fa:papers/010_lggr_i_evaluated_path_kernels/lean4/20_bool_dashboard_minimality.lean:bool_dashboard_cannot_be_exact_diagnostic_dashboard`; `LGGR@0b026fa:papers/010_lggr_i_evaluated_path_kernels/lean4/21_carrier_kernel_quotient.lean:green_mixed_forces_negative_defect, green_mixed_strict_pass_gap, sample_green_mixed_forces_ngd`; `LGGR@0b026fa:papers/020_lggr_ii_organizational_gluing/lean4/03_non_additivity.lean:three_binary_defects_sum_can_leave_binary_range`; `LGGR@0b026fa:papers/020_lggr_ii_organizational_gluing/lean4/05_detector_adequacy.lean:zero_defect_does_not_imply_all_pass, aligned_local_product_forces_zero_defect, aligned_validator_proxy_collapsing_detector`; `LGGR@0b026fa:papers/010_lggr_i_evaluated_path_kernels/lean4/19_defect_kind_normal_form.lean:defectKind, defect_packet_eq_iff_defect_kind_eq`.
- Layer `4_LOCAL_GLOBAL_AND_L1_GEOMETRY`, code `LGGR-EVALUATOR-GLUING-DEFECT-BOOL-CORE-AND-CARRIER-MIXING`. Edges in: DER-05 (extends_to), DER-121 (extends_to), TFQ-0558 (extends_to), OWE-01 (requires_admission).
- Theorems carried: 56. Main statements: `delta_trichotomy`, `sumDelta_eq_pgd_minus_ngd`, `egd_add_sumDelta`, `failures_eq_ngd_add_lrgr`, `delta_plus_local_determines_global`, `no_bool_key_exact`, `key4_exact`, `green_mixed_forces_negative_defect`, `green_mixed_strict_pass_gap`.
- Restated against the legacy:
  - Legacy Primitive-Difference quotient factorisation is stated as equality of explicit classifiers (diagClass, kindOf), with no quotient type.
  - The Bool-key claim is sharpened: four diagnostic classes occur, so 3 key values also fail and 4 suffice (key4_exact); the legacy stated three distinct classes.
  - Legacy proofs using Classical.choice or simp are replaced by constructive proofs by cases and omega.
  - Dashboard statements are over named sample lists (fixtures), not general results.
  - Part B keeps every legacy hypothesis; the joint-class equality is used to transport local greenness, and to place the forced trace in the class; the carrier maps are arbitrary.
  - Tier 07 and 13 dashboard conjuncts (equal length; EGD, NGD, PGD, ZDR differences) are all carried on the chosen sample pairs.
- Admissions: `S0_lean_core_host` (DAG); named in the docstring: Bool to Int embedding b2i; EvalTriple record, List samples, structural counts; DecidableEq through decide; supplied carrier and verdict maps (Part B); key comparison class Bool, Fin 3, Fin 4.
- Axioms seen: 42 none, 1 {propext}, 13 {Quot.sound, propext}.
- Mutations: 27 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review: First round VERIFIED with six minor points; fixing them changed three statements (two dashboard countermodels gained the conjuncts the legacy tiers state, and `key4_exact` now maps into `Fin 4`). Second round VERIFIED: the reviewer showed in Lean that each new mutant statement is false.
- Not carried:
  - Primitive-Difference ResidualQuotient and classOf packaging
  - real-weighted evaluated-mass inequality (only the finite counting form)
  - legacy tiers beyond those listed in the assignment
- Status: **VERIFIED**.

### B17: `WitnessedDifference.CompletionRelativeObstruction` (DER-163)

- File `fm/lean/Math/WitnessedDifference/CompletionRelativeObstruction.lean`, receipt `docs/wdp_completion_relative_obstruction_verification.json`, mutation test `tests/test_completion_relative_obstruction_mutations.py`. Copy share against the legacy text: 7.7%.
- Legacy sources: `LGGR@0b026fa:papers/040_lggr_iv_finite_presentations_completion_relative/lean4/core.lean:finite_stage_identity`; `LGGR@0b026fa:papers/040_lggr_iv_finite_presentations_completion_relative/lean4/core.lean:thread_compatibility`; `LGGR@0b026fa:papers/040_lggr_iv_finite_presentations_completion_relative/lean4/core.lean:no_integral_global_solution`; `LGGR@0b026fa:papers/040_lggr_iv_finite_presentations_completion_relative/lean4/core.lean:finite_stage_collision_iff`; `LGGR@0b026fa:papers/040_lggr_iv_finite_presentations_completion_relative/lean4/core.lean:finite_notFinDesc_iff_collisions`.
- Layer `3_FINITE_OBSTRUCTION_AND_GAUGE`, code `LGGR-COMPLETION-RELATIVE-2ADIC-OBSTRUCTION-MOVING-WITNESS`. Edges in: TFQ-0645 (extends_to), OWE-01 (requires_admission).
- Theorems carried: 22. Main statements: `thread_identity`, `stage_solvable`, `stage_compatible`, `no_integral_solution`, `local_solvable_global_unsolvable`, `stage_factors_iff`, `moving_witness_below`, `moving_witness_all`, `collision_blocks_factor`.
- Restated against the legacy:
  - A bounded-stage form (stages i < m) is added beside the legacy form over every i : Nat.
  - Thread compatibility is stated as 2^n | x (n+1) - x n.
  - The decoder is built by an explicit search over the state list, so no choice is used.
- Admissions: `S0_lean_core_host` (DAG); named in the docstring: Int carrier (2-adic limit prose only); complete enumeration xs; default output y0; DecidableEq on target; Nat-coded stages; stage bound by given m.
- Axioms seen: 3 none, 11 {propext}, 8 {Quot.sound, propext}.
- Mutations: 17 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review: First round REFUTED: `all_stages_collide_not_descent` assumed completeness of an enumeration that is not complete for its carrier, so the fixture was vacuous. The fixtures now live on `Fin 4` with the decided `fin_states_complete`; `collision_blocks_factor` was added and the left-out list was completed. Second round VERIFIED; weak mutants were then replaced.
- Not carried:
  - The 2-adic limit -1/3 (completion is prose).
  - Claim P1, no completion laundering, as a general principle (documentation).
  - not_FinDesc_iff: unfolding of the definition, absorbed into moving_witness_all.
  - reflection_descent_criterion: an rfl restatement of its definition.
  - finite_chain_limit_nonempty and overlap_dual_residual: other topics (pulled-back threads, overlap duals), not part of this slice.
  - stage_collision_witness is carried as collision_blocks_factor.
- Status: **VERIFIED**.

### B18: `WitnessedDifference.CfNegativeMassFixtures` (DER-164)

- File `fm/lean/Math/WitnessedDifference/CfNegativeMassFixtures.lean`, receipt `docs/wdp_cf_negative_mass_fixtures_verification.json`, mutation test `tests/test_cf_negative_mass_fixtures_mutations.py`. Copy share against the legacy text: 0.0%.
- Legacy sources: `CW@15df75f:papers/003_bell_positive_extensions_and_projection_residuals/lean4/Bell/Comparison.lean:cf_gt_twice_negative_mass`; `CW@15df75f:papers/003_bell_positive_extensions_and_projection_residuals/lean4/Bell/Comparison.lean:ranking_reversal`; `CW@15df75f:papers/003_bell_positive_extensions_and_projection_residuals/code/bell_certificates.py`; `LGGR@0b026fa:papers/070_lggr_vii_projection_residuals_and_witness_composition/lean4/LggrVII.lean:ghz_rnd2_cf_gt_two_neg_mass_and_order_reversal`; `LGGR@0b026fa:papers/070_lggr_vii_projection_residuals_and_witness_composition/code/lggr_vii_core.py:build_pstar_behavior`.
- Layer `4_LOCAL_GLOBAL_AND_L1_GEOMETRY`, code `CW-LGGR-CF-NEGATIVE-MASS-MERMIN-PSTAR-Q58-FIXTURES`. Edges in: DER-94 (extends_to), DER-116 (extends_to), TFQ-0690 (extends_to), OWE-01 (requires_admission).
- Theorems carried: 33. Main statements: `packing_weak_duality`, `nmin_weak_duality`, `pstar_packing_optimum`, `pstar_nmin_optimum`, `q58_packing_optimum`, `q58_nmin_optimum`, `pstar_cf_gt_twice_nmin`, `ranking_reversal`.
- Restated against the legacy:
  - Optima are over rational points (Int vectors at every positive scale), not over Real as in the Mathlib legacy.
  - Values 45/64, 3/4, 25/256, 1/8 are derived from explicit certificates through general weak-duality lemmas, not hard-coded as in the LggrVII statement.
  - Common scale is 768, not 256, because p* has entries with denominator 768.
  - The legacy CF <= 7 N_min remark for p* is not carried.
- Admissions: `S0_lean_core_host` (DAG); named in the docstring: Int scaling of rational data (common scale 768); Nat-indexed assignments and cells with bit arithmetic; certificate vectors supplied as literals from the Python replay, checked by decision; decide +kernel for the 64-term checks; no-signalling only; quantum realisability not established.
- Axioms seen: 12 {propext}, 21 {Quot.sound, propext}.
- Mutations: 20 statement mutants, all fail to compile; the unmodified module compiles in the same test.
- Review: First round VERIFIED: each optimum is backed in both directions (a feasible point at scale 1 and a dual certificate that bounds every feasible `Int` vector at every scale), the hypotheses of the comparison theorems are discharged by the four fixture optima, and the tables and certificate vectors match `scripts/check_cf_negative_mass.py` and the stored digests. Three minor points fixed by the lead: a source path, three added mutants, and a forged-dual fixture moved to one unit outside the range.
- Not carried:
  - CF <= 7 N_min for p*
  - five-setting 5x5 and chained 3x3 tables
  - isotropic and family lines CF = max(0, 2v-1), N_min = max(0, v-1/2)
  - real-valued optimality
  - quantum realisability of either table
- Status: **VERIFIED**.

## 6. Shared registries and decisions taken by the lead

- `lakefile.toml`: 13 roots appended to `WitnessedDifference`, one to `ProjectionObstruction`, and one new root library `ReportGroundedImprovement` (default target and `[[lean_lib]]`). B05 is a root library because it imports the root module `ProfilePreorderAndGenerator`, as the plan says.
- `scripts/check_primitive_difference.py`: 15 `MODULES` and 15 `RECEIPTS` entries appended.
- `dag/derivation_dag.json`: 15 nodes, 15 inventory entries and 51 edges appended (15 `requires_admission`, 36 `derives` or `extends_to`); DERIVED count 322 to 337; the TFQ-0549 statement and theorem lists; the theorem count of `WdpBatch2` in the inventory; two entries appended to the `python_checks` of TFQ-0544 and two to those of TFQ-0549. CRLF kept.
- `scripts/wdp_adversarial_critiques.py`: `_LEGACY_WAVEB_ADV1` and `_LEGACY_WAVEB_ADV2` appended (both adversaries); `dag/tripartite_correspondence_audit.*` regenerated first, then `dag/test_gap_catalog.*`, each with its original line endings.
- Hardcoded counts updated in the six count tests and in the CI assert on `len(checker.MODULES)`.
- Ids: assigned in slice order from the next free id on the base, which is DER-150 on `f2e7db4` (wave 3 holds DER-122 to DER-149). If this wave merges as it is, the next free id is DER-165. If another change that adds DAG nodes merges first, the ids, the counts and the catalogs have to be assigned again, as was done once for wave 3.
- `research_map_refs` of each new node are copied from its first `derives` parent, or from its first parent when it has none.
- Layers: the layer strings were chosen by the workers from the existing vocabulary and accepted by the lead (B02, B04, B08, B09, B13 and B17 flagged theirs as the nearest fit). They are easy to change.
- Edges: a `derives` edge is used only where the module uses the parent's module through its imports (B01 from DER-115 and, through it, TFQ-0003; B04 from TFQ-0660; B05 from DER-26; B09 from TFQ-0553; B10 from DER-51; B11 from DER-118; B13 from DER-116). Every other edge is `extends_to` with a note that says what the relation is.

Plan attach lists against the edges made:

| Slice | Plan attach | Edges made | Not used | Added |
|---|---|---|---|---|
| B01 | none | DER-115, TFQ-0003, DER-51, TFQ-0544 | none | DER-115, TFQ-0003, DER-51, TFQ-0544 |
| B02 | none | DER-69, TFQ-0666 | none | DER-69, TFQ-0666 |
| B03 | none | DER-117, DER-26 | none | DER-117, DER-26 |
| B04 | none | TFQ-0660, TFQ-0626, DER-118 | none | TFQ-0660, TFQ-0626, DER-118 |
| B05 | none | DER-26 | none | DER-26 |
| B06 | none | DER-13, TFQ-0588, TFQ-0627, DER-64 | none | DER-13, TFQ-0588, TFQ-0627, DER-64 |
| B07 | none | DER-91 | none | DER-91 |
| B08 | none | DER-41, DER-01 | none | DER-41, DER-01 |
| B09 | none | TFQ-0553, DER-11 | none | TFQ-0553, DER-11 |
| B10 | none | DER-51, DER-50, DER-55 | none | DER-51, DER-50, DER-55 |
| B11 | none | DER-118, DER-52, DER-05 | none | DER-118, DER-52, DER-05 |
| B13 | none | DER-116, TFQ-0622 | none | DER-116, TFQ-0622 |
| B16 | none | DER-05, DER-121, TFQ-0558 | none | DER-05, DER-121, TFQ-0558 |
| B17 | none | TFQ-0645 | none | TFQ-0645 |
| B18 | none | DER-94, DER-116, TFQ-0690 | none | DER-94, DER-116, TFQ-0690 |

OWE-07 and OWE-10 are OWED nodes; an edge from an OWED node to a DERIVED node has to be a `requires_admission` edge for an admission the module declares, and none of these modules declares one of those. The added parents are the modules that the slice imports, or the nearest module that states the same pattern. The other unused entries were dropped when the slice assignments were written because the module shares no statement with that node; each kept edge carries a note. For the two check slices the plan lists DER-13, DER-30, DER-55 and TFQ-0544 (B14) and DER-47 and TFQ-0549 (B15); each script is attached to one node only, TFQ-0544 and TFQ-0549, and the B14 reviewer found DER-55 unrelated to the script.

Changes outside the files the prompt lists, for the author to accept or reject:

1. `scripts/check_wave2_and_po.py`: the hardcoded census of `ProjectionObstruction` receipts goes from 24 to 25. Without it `validate_derivation_dag.py --run-checks` fails, because B01 adds one receipt.
2. `.github/workflows/verify-genesis.yml`: `ReportGroundedImprovement` is added to the explicit `lake build` line of the receipt step, because that step checks every registered receipt and the new root library is not built otherwise; and one step is added that runs the 15 new mutation tests with `OMEGA_TEST_LEAN_MUTATIONS=1` and the two new unit-test files, after the wave 3 step of the same kind. The B18 mutation test compiles 20 mutants of about 40 seconds each, up to four at a time.
3. `dag/derivation_dag.json`: the `python_checks` lists of TFQ-0544 and TFQ-0549 gain the B14 and B15 scripts and their tests. This is how wave A attached its check script to DER-94.
4. `research/reviews/2026-11-10-wdpbatch2-rp2-docstring-correction.md`: the correction note that B12 asks for.
5. The branch is `claude/project-thread-5gm1tz`: the session that ran this wave can push to that branch only.

Not made by the session that built this wave: commit `357d552` on this branch (pushed on 2026-11-10 at 21:15 UTC under the repository owner's name, after the merge of main) changes `timeout-minutes` of the `primitive-difference` job from 25 to 90 and adds `research/reviews/2026-11-10-pr36-merge-integration.md`, an independent record of the merge by the owner's Codex session. Its census of the merged tree agrees with the counts in section 1.

## 7. Verification

Run in the cloud session on the merged tree (the branch with main `f2e7db4` merged in), Lean 4.33.0. GitHub Actions was not starting jobs on this repository, so the `run:` steps of `.github/workflows/verify-genesis.yml` were run locally, one job at a time, each step with the environment the workflow gives it (checkout and toolchain installation steps are skipped; the build step is `lake build`). Times are wall-clock on the cloud machine.

- `CI job offline-verification, step "Verify preserved record"`: exit 0 in 4s
- `CI job offline-verification, step "Validate derivation DAG"`: exit 0 in 0s
- `CI job offline-verification, step "Test corruption and answer misassociation"`: exit 0 in 1m42s (769 unittest tests in 1 run(s), 172 skipped)
- `CI job offline-verification, step "Run code/python/tests suite and verify failing test rejection"`: exit 0 in 7s (pytest: 484 passed, 5 skipped)
- `CI job offline-verification, step "Run Rust kernel test suite (debug and release)"`: exit 0 in 5s (cargo: 18 passed, 0 failed)
- `CI job primitive-difference, step "Build the dependency-free Lean module (lean-action build: lake build)"`: exit 0 in 0s
- `CI job primitive-difference, step "Check every theorem and its axiom dependencies"`: exit 0 in 4m26s (235 registered modules, every receipt verified)
- `CI job primitive-difference, step "Strict compiled-artifact coverage and Lean-bound receipt verification"`: exit 0 in 11s (pytest: 8 passed)
- `CI job primitive-difference, step "Prove receipt gate rejects compilable theorem removal and weakening"`: exit 0 in 1m48s (12 unittest tests in 1 run(s))
- `CI job primitive-difference, step "Prove OccurrenceLadder statement mutations fail to compile"`: exit 0 in 11s (2 unittest tests in 1 run(s))
- `CI job primitive-difference, step "Prove legacy wave 1 statement mutations fail to compile"`: exit 0 in 42s (16 unittest tests in 8 run(s))
- `CI job primitive-difference, step "Legacy wave 2 statement mutations fail to compile"`: exit 0 in 6m00s (39 unittest tests in 19 run(s))
- `CI job primitive-difference, step "Prove PricedObservation (Codex slice C) statement mutations fail and digests match"`: exit 0 in 1m37s (4 unittest tests in 2 run(s))
- `CI job primitive-difference, step "LGGR/PFP/CW wave A statement mutations fail to compile"`: exit 0 in 59s (16 unittest tests in 8 run(s))
- `CI job primitive-difference, step "Legacy integration wave 3 statement mutations fail to compile"`: exit 0 in 8m55s (71 unittest tests in 29 run(s))
- `CI job primitive-difference, step "LGGR/PFP/CW wave B statement mutations fail to compile"`: exit 0 in 7m19s (111 unittest tests in 17 run(s))
- `CI job primitive-difference, step "Check Omega admission replay against WDP histories"`: exit 0 in 1m46s (4 unittest tests in 1 run(s); `validate_derivation_dag.py --run-checks`: 113 checks executed)
- `lint script of the lead, kept in the session and not in the repository (files, line endings, revision hashes against the three pins, the retired label, claim-hygiene words in docstrings and node text, theorem lists against the files, the axiom census)`: ALL OK for the 18 slices
- `python3 scripts/check_primitive_difference.py --module <M> --verify-receipt, for the 15 new modules and WitnessedDifference.WdpBatch2, on the merged tree`: 16 of 16 pass; the receipt files are byte-identical to the ones reviewed before the merge
- `python3 scripts/verify_genesis_record.py; python3 scripts/validate_derivation_dag.py; python3 -m unittest discover -s tests, on the head that includes commit 357d552 (timeout line and one note file, not made by this session)`: exit 0; 76 anchored files; 769 tests OK, 172 skipped. The two CI job runs above were made on the merge commit ecd5f53, one commit earlier
- `hosted checks on the pull request (GitHub Actions)`: on the two heads before the merge of main, both jobs ended after 3 seconds with no runner assigned, as on main since 2026-11-10 09:06 UTC (re-run once, same result); for the merged head no check run had been created 35 minutes after the push; not caused by this change

Job time. The `primitive-difference` steps took 33m54s here with the Lean build already cached; the wave 3 mutation step that is now on main is 8m55s of that and the wave B mutation step is 7m19s, so main alone is at about 26m35s here. On main the job has `timeout-minutes: 25`. The last green hosted run (main `a1d892f`) took 20m03s before the PricedObservation, wave A, wave 3 and wave B steps existed, and its steps ran about 1.2 to 1.4 times slower than the same steps here. By those ratios a hosted run of these steps takes about 40 to 48 minutes plus the build (main alone about 31 to 38), so it passes 25 minutes with or without this wave; that is an estimate, not a measurement. The session that built this wave did not change the limit. Commit `357d552` on this branch, pushed on 2026-11-10 under the repository owner's name, raises it to 90 minutes; its note `research/reviews/2026-11-10-pr36-merge-integration.md` says the owner's Codex session made the change while it checked the merge.

One flake was seen in a test this wave does not change: on the first `python3 -m unittest discover -s tests` straight after the Lean build of the merged tree, `tests/test_admission_replay.py` hit its own 60-second limit on `lake env lean --run scripts/admission_replay_walk.lean` (one error, its four tests not run). It passed in about one second on re-run and passes in the job runs recorded above.

Text lint: the claim-hygiene words of the validator and of the catalog generator do not occur in the new docstrings, node texts or edge notes; the retired four-letter label occurs nowhere in the added lines; every revision hash in the new files is one of the three pins; the regenerated catalog files keep their line endings.

Reviewer attack list (Lean slices): unused hypotheses, by deleting each one in a scratch copy; vacuity and joint satisfiability of the hypotheses; statement against docstring and node text, sentence by sentence; comparison with the legacy statement, including dropped results and reproduced defects; minimum claims (task, class, cost, lower bound over exactly that class, attainment); whether each negative fixture fails the conclusion for the reason it names; definitions that make a theorem easy; the admissions list and the layer; the axiom census; which main theorems no mutation touches. For the two scripts: exactness, whether each refusal control is refused for the right reason (by disabling the targeted check), at least five forged certificates, verdict labels, and one fixture value recomputed by an independent method.

What the reviewers did not check, in their own words: the fit of layer strings and of the DAG edges (they had no access to the plan); B01, B05 and B09 reviewers applied the mutations by hand in place of running the test harness (the lead ran every harness); the B18 reviewer argued that each hypothesis is needed and did not delete them one by one, and did not read the legacy CW `NegativeMassFamilies.lean`; the B07 reviewer read the first 120 lines of the legacy `meron_witness.py`; minor findings fixed after a slice's last round were not sent back to the reviewer: the lead checked them with the census, the unit tests and the mutation tests. That covers the theorem `hill_half_count_minimum` (B08), `box_pairing_le_nine` (B10), the behaviour changes of the B15 script (a free witness preferred over a torsion one, stricter Smith normal form checks, the rank-0 case), the three B18 fixes, and small text edits by the lead (one B01 node sentence, the B02 fixture list, two B10 edge notes, the B12 qualifier and its citation of the legacy challenge). The B14 additions (K9 and the torus) did go back to the reviewer. The B14 reviewer could not confirm from a record that the certificate literals were found with `exact_quotient_l1`; it confirmed that the solver reproduces them exactly.

## 8. What remains, ranked

1. **A spanning-forest construction on finite edge lists** (unlocked by B06 and B13). B06's `gauge_iff_even_closed` takes the root walks as supplied data, and B13 lacks the converse (even total charge on a connected graph is satisfiable). One constructive forest on edge lists discharges the first and gives the second. The plan's "frustration index (on B06)" needs the same construction. Next step: a slice that builds `RootPaths` for every finite edge list by recursion on the list.
2. **The general mod-m torsion certificate in Lean** (unlocked by B12 and B15). B12 has the `RP^2` instance and B15 checks torsion witnesses in Python only. The general statement (an integer chain with boundary 0 mod m and pairing nonzero mod m is not paired by an integer coboundary) is a short core-only theorem beside `Cochain.nonzero_pairing_not_boundary`. The plan's "toric CW surfaces (on WdpBatch2)" would sit on it.
3. **CF bounds in certificate form** (the plan's C-CFBOUND and C-LPCERT, unlocked by B18 and B01). B18's `packing_weak_duality` and `nmin_weak_duality` are stated over arbitrary index lists and incidence, so `CF <= 7 N_min` for `p*` and the 5 x 5 and chained 3 x 3 tables are certificate checks on the same lemmas. Cost: compile time; B18 already takes about 40 seconds.
4. **Rational forms of the Int minima** (B01, B10, B14). B18 quantifies over every scale; B10 and B01 fix the scale and admit "Int potentials only". The same shape removes that admission.
5. **Minimax over all decoders** (B04): that the infimum over decoders on a finite history set is half the maximal width. The per-fibre attainment is there; the global statement needs the midpoint decoder on a finite carrier.
6. **Text follow-ups on the Omega side** that need the author's approval because they are outside this wave: the derivation paper of TFQ-0549 and the docstring of `rp2_column_sum_even` (section 4).
7. **Items that need a real-number layer or larger reconstruction**: non-integer Hill exponents and the second half of Lemma B part 2 (B08), the 2-adic limit (B17), the real-weighted mass inequality (B16), randomized decoders (B04), the purification-event count (B05), the dense-spine benchmark (B14).
8. Items not carried, per slice (section 5). None blocks a wave C slice.

The other wave C candidates of `PLAN.md` (C-NONAB, C-HODGE, C-SIDEBITS, C-PREFIX, C-ASSOC, C-FWDDIFF and the rest) do not depend on wave B and stay as planned.
