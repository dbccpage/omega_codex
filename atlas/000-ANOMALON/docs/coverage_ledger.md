# Anomalon v000 Coverage Ledger

**AuthorityEffect:** None.
**Branch:** `anomalon/v000-formalization`
**Lean Package:** `lean/AnomalonV000/` (`leanprover/lean4:v4.35.0`, `Init` only)
**Rust Crate:** Deferred per user instruction (`skip rust code for now`).

---

## 1. Source Corpus Coverage

| Source Document | Size | Inspected Scope | Mapping / Status |
| --- | --- | --- | --- |
| [Foundation question](https://github.com/dbccpage/omega_codex/blob/e3109821f4/experiments/.0_project_anomalon_codename_woland/foundations/foundations_v0.1.md) | 380 lines | Full framing and question constraints | Scoped into `paper.md` §1 and §13; philosophical questions excluded from proof budget per task instructions. |
| [Foundations v2](https://github.com/dbccpage/omega_codex/blob/e3109821f4/experiments/.0_project_anomalon_codename_woland/foundations/foundations_v2.md) | 33,034 lines | Headings indexed; Investigations 000–001, 016–017 (`F305`–`F322`) read directly | Finite acquisition, directed/protected/adversarial repair formalized in `Acquisition.lean` and `DirectedAdversarialRepair.lean`. |
| [Foundations v3](https://github.com/dbccpage/omega_codex/blob/e3109821f4/experiments/.0_project_anomalon_codename_woland/foundations/foundations_v3.md) | 14,094 lines | Key sections across Investigations 017–023 (`F313`–`F507`, `CM22`–`CM33`, `CM43`) | Formalized across 7 extension modules; `CM33`(a) repaired in `OperadsAndAntibodies.lean`; `CM33`(b)–(d) are tracked in `GAP-05`. |
| `lean/001_monotone_acquisition.lean` (commit `cadf195c02`) | 602 lines | Full audit via `task-117` (exit `1`) + line inspection | 5 compile errors + 4 `sorryAx` theorems documented and repaired in `Acquisition.lean`; original file preserved untouched. |

---

## 2. Coverage of the 12 Required Extension Topics

| # | Required Topic | Lean Module | Key Declarations & Executable Pieces | Countermodels Included | Status |
| --- | --- | --- | --- | --- | --- |
| 1 | Directed and protected repair | `DirectedAdversarialRepair.lean` | `DiGraph`, `reachProtected`, `backReachProtected`, `protected_reach_certificate_iff` (`F313`), `protCert_bracket`/`protCert_union_closed`/`protCert_inter_closed` (`F320`/`F340`), `protected_acquisition_iff_hits_cuts` (`F315`/`F316`) | `f340_interval_not_all_certs` | `CHECKED_LEAN4` |
| 2 | Adversarial repair | `DirectedAdversarialRepair.lean` | `AdvGame`, `cpre`, `winSure`, `winRank`, `extractActionFrom`, `not_winSure_iff_advTrap`, `winning_step_has_action`, `adv_cap_mono` (`F322`) | `existential_not_sure_winning`, `blind_partial_obs_obstruction` (`F358`) | `CHECKED_LEAN4` |
| 3 | Resource-bounded acquisition | `Acquisition.lean`, `DirectedAdversarialRepair.lean` | `execMinCostHittingSet`, `execCegarHS`, `min_weight_upward_iff`/`pos_weight_argmin_iff` (`F369`), `boundedPath_iff_liftedPath` (`F314`), `bottleneck_iff_threshold_reach` (`F321`) | `zero_weight_argmin_countermodel` (`F369`), `zero_cost_lift_nonminimal` (`F341`) | `CHECKED_LEAN4` |
| 4 | Generative closure | `GenerativeAndConservative.lean` | `FinOp`, `genClosure`, `invariant_escape_iff` (`F353`), `maximal_invariant_reduction` (`F365`), `protected_gen_orderConvex` (`F367`) | `cm43_binary_escape_not_antitone` (`CM43`), `f366_reachable_protection_not_universal` (`F366`) | `CHECKED_LEAN4` |
| 5 | Conservative extension | `GenerativeAndConservative.lean` | `strong_conservative_lift_word` (`F392`), `conservative_exactness_obstruction` (`F386`), `quantitative_conservative_lift_bound` (`F387`, exact `QFrac`), `model_conservative_obstruction_persists` (`F383`) | `forward_only_lift_phantom_countermodel` (`F392`), `atomic_macro_bypass_countermodel` (`F371`/`F355`) | `CHECKED_LEAN4` |
| 6 | DDC tape semantics | `ContextualRewritingAndTapes.lean` | `PartialTapeMonoid`, `CtxTapeEq`, `ctxTapeEq_sound_rewrite`, `ctxTapeEq_greatest` (`F391`/`F414`), `ComposableCost`, `IsMinCost`, `boundary_subadditivity` (`F415`/`F483`) | `f390_endpoint_eq_not_tape_eq` (`F390`), `cm24_boundary_indexed_opt_beats_greedy` (`CM24`) | `CHECKED_LEAN4` |
| 7 | Contextual rewriting | `ContextualRewritingAndTapes.lean` | `lemma_s6_contradiction` (`F318-S6`), `congInterior`/`congClosure` adjunctions (`F336`/`F346`/`F360`), `restrictedKernel_isCong_iff` (`F361`), `FutureObsEq` + Myhill–Nerode `futureObsEq_coarsest` (`F389`) | `f361_non_concat_closed_still_cong`, `f337_witness_refinement_nonunique`, `f388_future_observation_obstruction` | `CHECKED_LEAN4` |
| 8 | Certified learning | `CertifiedLearning.lean` | `SoundKnowledge` bijection (`F424`/`F426`/`F431`), `finite_learning_bound` (`F425`/`F452`), `uncommitted_join_exists_iff` (`F445`), `RStar` + `certified_transition_invariant` (`F449`), `particular_transfer_sound_iff` (`F427`/`F454`), executable `groundedClosure` (`F451`) | `particular_succeeds_universal_fails` (`F454`), `transport_nonunique_not_conflict` (`F450`), `structural_validity_not_historical_fidelity` (`F453`), `f451_circular_justification_excluded`, `f451_alternative_proof_survives` | `CHECKED_LEAN4` |
| 9 | Operad applicability | `OperadsAndAntibodies.lean` | `unique_weakest_pre_iff` (`F420`), type-guarded `ColouredMulticat` (`CM33`(a)), `WithNull`, `TwoSidedIdeal`, executable `DecTwoSidedIdeal`/`quotExec`/`taintIdeal` (`F501`) | `f420_no_unique_weakest_pre` (`F420`), `concrete_taint_absorbs` (`F501`) | `CHECKED_LEAN4` |
| 10 | Antibody scope | `OperadsAndAntibodies.lean` | 10-target `AntibodyTarget`/`ScopedAntibody`, `antibodyUnion`, `antibodyPullback`, `operad_antibody_conflict` (`F502`), `two_signal_sound_iff` (`F423`), `fdpLeThreshold` (`F406`) | `antibody_not_domain_impossibility` (`AB168`), `f423_individually_unsound_jointly_sound`, `independent_two_signal_nonzero_fp` (`F423`), `treg_fdp_gate_exact` (`F406`) | `CHECKED_LEAN4` |
| 11 | Structural recognition | `StructuralRecognition.lean` | `SolutionShape`/`transportShape` (`F494`), `transitive_aut_preserves_invariant` (`F482`), `f485_query_lower_bound` (`F485`), executable `dispatchTable` + `dispatch_sound_of_kernel` (`F486`), `f489_embedding_collision_blocks` (`F489`), `orthogonal2x2_det_sq_eq_one` | `cm22_cyclic_transitive_not_full_sym` (`CM22`), `f487_span_local_not_sound` (`F487`), `cm25_nonunique_min_signatures` (`CM25`), `cm26_nonunique_min_context` (`CM26`), `cm27_sparse_wire_breakeven` (`CM27`) | `CHECKED_LEAN4` |
| 12 | Compositional solution generation | `CompositionalGeneration.lean` | `BilateralReduction.comp` (`F488`/`F500`), executable `glueTree` + `arcConsistent_glueTree_valid` (`F503`), `SumCount` (`CM30`), `CoversFrom` + `f491_monotone_coverage` (`F491`), `succ_only_bound` | `forward_only_fails_obs_reflection`, `cm29_three_cycle_h1_obstruction` (`CM29`), `cm30_avg_insufficient_sumcount_hom` (`CM30`), `cm31_finite_sample_underdetermined` (`CM31`), `f506_revision_can_shrink_coverage` (`F506`), `cm32_succ_vs_double` (`CM32`/`F507`) | `CHECKED_LEAN4` |

---

## 3. Pass-1 Audit: `001_monotone_acquisition.lean` Defects & Mathlib Duplications

### Elaboration Defects Repaired in `AnomalonV000/Acquisition.lean`

1. Line 337 (`maximal_infeasible_hit_iff_minimal_edge_complement`): `x ∉ Finset.univ \ E` used where `x ∈ E` expected.
2. Line 366 (`minimal_edges_of_hitting_representation`): `.2` used instead of `.1` on `hRep`.
3. Line 368 (`minimal_edges_of_hitting_representation`): `.1` used instead of `.2` on `hRep`.
4. Line 370 (`minimal_edges_of_hitting_representation`): `rfl` used instead of `(univ_sdiff_sdiff_cancel E).symm`.
5. Line 468 (`blocker_involution`): missing `False.elim` turning `False` into `H E`.

### Mathlib Duplications Removed (Pass-1 Used Monolithic `import Mathlib`)

| Pass-1 Symbol (`001_monotone_acquisition.lean`) | Existing Mathlib Equivalent | Disposition in `AnomalonV000` |
| --- | --- | --- |
| `ProperSubset` | `SSubset` (`⊂`) | Replaced by `BitSet.ssubset` in `Init`-only `Core.lean`. |
| `UpwardClosed` | `IsUpperSet` / `Monotone` | Kept as lightweight `BitSet` predicate without Mathlib dependency. |
| `Intersects` | `(A ∩ B).Nonempty` | Replaced by Boolean-backed `BitSet.intersects` + `intersectsb`. |
| `AreDisjoint` | `Disjoint` | Replaced by `BitSet.disjoint` + `disjointb`. |
| `IsClutter` | `IsAntichain (· ⊆ ·)` | Kept as `BitSet` predicate inside `Acquisition.lean`. |
| `exists_max_card`, `exists_min_card` | `Finset.exists_max_image`, `Finset.exists_min_image` | Compressed into one parametric `exists_extremal_list` with `exists_max_key`/`exists_min_key`. |
| `univ_sdiff_sdiff_cancel` | `compl_compl` | Replaced by `BitSet.compl_compl`. |

---

## 4. Aleph Canonical-Owner Deduplication Crosswalk

Existing repository owners under `fm/lean/Aleph/` were verified on disk and cross-referenced rather than duplicated inside `AnomalonV000`:

| Canonical Aleph Module (Existing Path) | Role Owned Upstream | Relationship to `AnomalonV000` |
| --- | --- | --- |
| `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean` | Report-collision obstruction `O`, `Factors`, `O_blocks_factors`, `realized_fiber_decode_iff` | Upstream owner; `StructuralRecognition.f489_embedding_collision_blocks` instantiates the Boolean applicability corollary. |
| `fm/lean/Aleph/0.0.0.0.4.Refinement.lean` | `Joint`, `joint_adequate`, `joint_least` | Upstream owner; not duplicated. |
| `fm/lean/Aleph/0.2.3.1.5.FutureFaithfulCompression.lean` | Partial-table `Stable`, `FutureEq`, `futureProfile`, `refineStep`, `HorizonEq` | Upstream owner; `ContextualRewritingAndTapes` adds `FutureObsEq` over combined `(obs, step)` with Myhill–Nerode coarseness proof. |
| `fm/lean/Aleph/0.8.6.1.0.OperadicInterface.lean` | Signature-level `Op`, `plug`, `graftCheck`, `sliceCheck`, `DdcStep`, `disposition` | Upstream owner; `OperadsAndAntibodies` adds type-guarded `ColouredMulticat` and two-sided null ideals (`F501`). |
| `fm/lean/Aleph/0.8.6.0.2.DetectorCustody.lean` | `DetectorSound`, `DetectorComplete`, `andDetector`, `orDetector`, `BoundReceipt`, `CustodyLink` | Upstream owner; `OperadsAndAntibodies` adds constructive Boolean false-positive disjointness (`F423`) and exact rational FDP gate (`F406`). |
| `fm/lean/Aleph/0.3.6.1.0.FiniteExhaustion.lean` | `Anomalon.Interaction` finite exhaustion | Upstream owner; not duplicated. |
| `fm/lean/Aleph/Core/0.3.TwoRulesObstructionAlgebra.lean` | Two-rules obstruction algebra | Upstream owner; not duplicated. |
| `fm/lean/Aleph/Core/0.4.RepairMinimality.lean` | Repair minimality | Upstream owner; not duplicated. |
| `fm/lean/Aleph/Core/0.7.OperadAndLocalBounds.lean` | Operad and local bounds | Upstream owner; not duplicated. |
| `fm/lean/Aleph/Core/0.8.ExecutableObstructionSearch.lean` | Executable obstruction search | Upstream owner; `Acquisition.lean` provides a self-contained `Init`-only `BitSet` CEGAR-HS proof for `AnomalonV000`. |

---

## 5. Coverage and Open Gaps

| Gap ID | Verified coverage | Remaining scope | Status |
| --- | --- | --- | --- |
| `GAP-01` | — | Offline Rust parity crate. | `DEFERRED_USER_INSTRUCTION` |
| `GAP-02` | `InfiniteFixedPoints` proves least and greatest fixed points for monotone powerset operators and a countable Kleene theorem under continuity. | The omega-iteration countermodel separates monotonicity from countable continuity. | `CHECKED_LEAN4` |
| `GAP-03` | `BeliefSynthesis.beliefWinSure_ranked_reaches_goal` bounds observation paths, on a term that many games cannot meet. `AuditRepairs.winning_belief_plays_to_goal` replaces it and bounds every play against a fair environment ([AUD-008](audit_001.md#aud-008)). | Probabilistic winning criteria: target 038 of the [campaign](campaign_029_043.md). | `CHECKED_LEAN4` |
| `GAP-04` | `SequentialTreg.finite_active_fdr`, `finite_stopped_overshoot_fdr`, and `finite_eprocess_markov_bound` cover stated finite ensembles. | Unconditional statistical control. The first-support counterexample obstructs extending the active-run bound to every run. | `CHECKED_ON_TERMS` |
| `GAP-05` | `CM33`(b) canonical edge keys and (c) the sign guard are checked in [SymbolGame](../../../atlas/ANA-004-SYMBOLGAME/lean/SymbolGame.lean). The [comment scanner regression suite](../../../omega_engine/moscow/operads/tests/test_lean_comment_scanner.py) exercises the registered hunter for (d). | Existing external consumers of legacy wire strings need a canonical key produced from the original endpoints. | `CHECKED_LEAN4_AND_PYTHON` |
| `GAP-06` | `TreewidthGluing.solveCSPBounded_spec` verifies solving a finite binary CSP with a supplied shape, running intersection and edge coverage. Success gives domain membership and constraint satisfaction, including isolated variables. Computed cycle and triangle cases separate satisfiability from local consistency. | Constructing the decomposition and general cohomological obstruction detection. | `CHECKED_ON_TERMS` |
| `GAP-07` | `CorpusTailAndChannel` checks selected countermodels. `SemiThueCM28` checks the executable step relation, cutoff obstruction, TM reduction and length-reducing decision procedure. | A class of computable functions with halting outside it: the old diagonal term cannot hold ([AUD-007](audit_001.md#aud-007)). Finishing coverage of the wider corpus. | `PARTIAL_COVERAGE` |
| `GAP-08` | `CorpusTailAndChannel` checks the parametric break-even inequality and the ratios from seven hash-verified historical input-token records. | Semantic acceptance probability and generalization across workloads. | `HISTORICAL_RECORDS_VERIFIED` |

### CM27 Historical Pilot Receipt

The seven JSON files in the [pinned Anomalon source tree](https://github.com/dbccpage/anomalon/tree/c1960e8cd5256aed9303aa5979f33b69a45f313f/omega_engine_atlas/coda_atlas/prompts/pilots) match all seven SHA-256 digests in [the metric summary](../../../atlas/ANA-004-SYMBOLGAME/prompts/template_operad_compressed.yaml). Recomputing from the source files gives the following.

| Pilot | Baseline input | Compressed input | Baseline lexical result | Compressed lexical result |
| --- | ---: | ---: | --- | --- |
| 004 | 2660 | 349 | Pass | Pass |
| 005 | 2578 | 168 | Pass | Pass |
| 006 | 2582 | 163 | Pass | Pass |
| 007 | 2570 | 149 | Pass | Pass |
| 008 | 2636 | 156 | Fail | Pass |
| 009 | 2579 | 137 | Pass | Pass |
| 010 | 2557 | 148 | Fail | Pass |
| Total | 18162 | 1270 | 5/7 | 7/7 |

The input-token ratio is `9081/635`. With an illustrative 500-token legend amortized across seven calls, the input-only break-even condition is `p_E / p_0 > 295/3027`. This threshold uses the model of cost in `cm27_parametric_breakeven_iff`. Pilot 008's seed arm has zero output and a lexical pass, which obstructs treating the stored flags as semantic acceptance. This receipt verifies stored bytes and arithmetic. A semantic acceptance estimate requires independently verified responses under specified model and workload terms.
