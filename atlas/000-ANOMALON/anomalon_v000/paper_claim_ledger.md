# Anomalon v000 Paper Claim Ledger

**AuthorityEffect:** None.
**Paper:** `paper.md` (v0.2.0, `DRAFT`)
**Lean Package:** `lean/AnomalonV000/` (`leanprover/lean4:v4.35.0`, `Init` only)
**Receipt source:** `docs/verification_receipts.md` (initial audit and v0.2.0 verification)
**Rust status:** Deferred per user instruction (`skip rust code for now`).

Abbreviations for exact `#print axioms` sets:
- `NONE` = `does not depend on any axioms`
- `P` = `[propext]`
- `PQ` = `[propext, Quot.sound]`
- `PCQ` = `[propext, Classical.choice, Quot.sound]`

---

## Core, Acquisition, and Hitting-Set Duality

| Claim ID | Corpus IDs | Lean Module & Declaration(s) | Exact Axioms | Status | Scope Fence |
|---|---|---|---|---|---|
| `ANM-001` | `F308`, `F421` | `Core.{galois_iff,perpL_closureL,closed_pair_iff}` | `NONE` | `CHECKED_LEAN4` | Generic Galois polarity between arbitrary predicate families; finite/infinite types. |
| `ANM-002` | Core | `Core.{lfpFin_is_fixed,lfpFin_least,lfpFin_mono_op}` | `PQ`, `NONE`, `PQ` | `CHECKED_LEAN4` | Finite `BitSet n` carriers only; stabilization after `n` steps requires `OpExt` (and `OpMono` for leastness/monotonicity). |
| `ANM-003` | Core | `Core.{BitSet.compl_compl,mem_allSubsets,card_lt_of_ssubset,weight_lt_of_ssubset_pos,exists_max_key,exists_min_key,QFrac.le_of_mul_le}` | `PQ` (keys/QFrac: `P`) | `CHECKED_LEAN4` | Finite `BitSet n` algebra, non-empty list extrema, exact cross-multiplied rationals `QFrac`. |
| `ANM-004` | `F305` (repaired) | `Acquisition.{exists_maximal_infeasible_superset,exists_maximal_infeasible_superset_dec,exists_maximal_satisfiable_superset,maximal_infeasible_antichain}` | `PCQ` (dec: `PQ`) | `CHECKED_LEAN4` | Repairs pass-1 `sorryAx` development over finite `BitSet n`; constructive `_dec` variant drops `Classical.choice`. |
| `ANM-005` | `F305` (repaired) | `Acquisition.{feasible_iff_hits_obstructions,obstruction_hypergraph_is_clutter,maximal_infeasible_iff_minimal_obstruction_compl,minimal_obstruction_iff_exists_maximal_infeasible}` | `PCQ` | `CHECKED_LEAN4` | Upward-closed predicates on `BitSet n`. |
| `ANM-006` | `F305` (repaired) | `Acquisition.{maximal_infeasible_hit_iff_minimal_edge_complement,minimal_edges_of_hitting_representation,minimal_representation_unique,exists_minimal_hitting_subset,hits_blocker_iff_contains_edge,blocker_is_clutter,blocker_involution,blocker_involution_empty_family,blocker_involution_empty_edge_case,minimal_feasible_iff_minimal_transversal,hitting_representation_iff_upward,nonmonotone_example_has_no_hitting_representation}` | `PCQ` | `CHECKED_LEAN4` | Fixes all 5 elaboration errors from `001_monotone_acquisition.lean` (lines 337, 366, 368, 370, 468); zero `sorryAx`. |
| `ANM-007` | `F306` | `Acquisition.{execObstructions_iff,execMinCostHittingSet_some_optimal,execMinCostHittingSet_none_iff,execCegarHS_some_optimal,cegar_strict_progress}` | `PQ` | `CHECKED_LEAN4` | Executable exhaustive/CEGAR hitting-set search over finite `BitSet n`; no asymptotic complexity bound claimed. |
| `ANM-008` | `F367`, `F376` | `Acquisition.orderConvex_iff_bipolar` | `NONE` | `CHECKED_LEAN4` | Order-convex predicates on `BitSet n` coincide with intersections of upward and downward closures. |
| `ANM-009` | `F369` | `Acquisition.{min_weight_upward_iff,pos_weight_argmin_iff,zero_weight_argmin_countermodel}` | `PQ`, `PCQ`, `PQ` | `CHECKED_LEAN4` | Positive weights align argmin with minimal feasible elements; zero weight breaks equivalence (witness formalized). |
| `ANM-010` | `F356`, `F363`, `D4`, `F005`, `F006`, `F362` | `Acquisition.{signed_obstruction_representation,unique_coarsest_repair_iff,helly3_no_common_answer,downward_iff_sub_maximal_satisfiable,polarity_covers_maximal_satisfiable}` | `PCQ`, `PQ`, `PQ`, `PCQ`, `P` | `CHECKED_LEAN4` | Finite signed exclusion clauses, coarsest repair criterion, 3-set Helly failure witness, downward polarity. |

## Directed, Protected, Resource-Bounded, and Adversarial Repair

| Claim ID | Corpus IDs | Lean Module & Declaration(s) | Exact Axioms | Status | Scope Fence |
|---|---|---|---|---|---|
| `ANM-011` | `F313`, `F320`, `F340` | `DirectedAdversarialRepair.{protected_reach_certificate_iff,protCert_subset_Imax,protCert_bracket,protCert_union_closed,protCert_inter_closed,f340_interval_not_all_certs}` | `PQ` (union/inter: `P`) | `CHECKED_LEAN4` | Finite `DiGraph n`; lattice interval `[I_min, I_max]` brackets certificates but not every intermediate set is a certificate (`F340`). |
| `ANM-012` | `F315`, `F316` | `DirectedAdversarialRepair.{capReachable_upward,protected_acquisition_iff_hits_cuts}` | `PQ`, `PCQ` | `CHECKED_LEAN4` | Finite capability menu `Fin m` over `DiGraph n`. |
| `ANM-013` | `F314`, `F321`, `F341` | `DirectedAdversarialRepair.{boundedPath_iff_liftedPath,bottleneck_iff_threshold_reach,zero_cost_lift_nonminimal}` | `PQ`, `PQ`, `NONE` | `CHECKED_LEAN4` | Non-negative natural edge weights and finite budget `B`; zero-cost edges defeat naive lifted minimality (`F341`). |
| `ANM-014` | `F322` | `DirectedAdversarialRepair.{not_winSure_iff_advTrap,winning_step_has_action,adv_cap_mono,existential_not_sure_winning}` | `PCQ`, `PQ`, `PQ`, `PQ` | `CHECKED_LEAN4` | Full-observation finite `AdvGame n a`; `winSure` differs from existential reachability. |
| `ANM-015` | `F358` | `DirectedAdversarialRepair.blind_partial_obs_obstruction` | `PQ` | `CHECKED_LEAN4` | 2-state finite blind-move countermodel only; see `ANM-044` for finite sure-winning synthesis. |

## Generative Closure and Conservative Extension

| Claim ID | Corpus IDs | Lean Module & Declaration(s) | Exact Axioms | Status | Scope Fence |
|---|---|---|---|---|---|
| `ANM-016` | `F353`, `F365`, `F367` | `GenerativeAndConservative.{genClosure_contains_L,genClosure_closed,genClosure_least,genClosure_mono_ops,invariant_escape_iff,maximal_invariant_reduction,protected_gen_orderConvex}` | `PQ` (`least`: `P`; `escape`/`max`: `PCQ`) | `CHECKED_LEAN4` | Finite `FinOp n` hypergraph closure built on `lfpFin`. |
| `ANM-017` | `CM43`, `F366` | `GenerativeAndConservative.{cm43_binary_escape_not_antitone,f366_reachable_protection_not_universal}` | `PQ`, `PCQ` | `CHECKED_LEAN4` | Finite countermodels showing binary escape fails antitonicity and reachable protection does not imply all-state closure. |
| `ANM-018` | `F392`, `F386`, `F387`, `F383`, `F371`, `F355` | `GenerativeAndConservative.{strong_conservative_lift_word,forward_only_lift_phantom_countermodel,conservative_exactness_obstruction,quantitative_conservative_lift_bound,model_conservative_obstruction_persists,atomic_macro_bypass_countermodel}` | `P`, `NONE`, `NONE`, `P`, `NONE`, `PQ` | `CHECKED_LEAN4` | Deterministic partial lifting, exactness and model-conservative persistence, exact `QFrac` bound, macro bypass witness. |

## Contextual Rewriting and DDC Tape Semantics

| Claim ID | Corpus IDs | Lean Module & Declaration(s) | Exact Axioms | Status | Scope Fence |
|---|---|---|---|---|---|
| `ANM-019` | `F318-S6`, `F336`, `F346`, `F360` | `ContextualRewritingAndTapes.{lemma_s6_contradiction,congInterior_isCong,congClosure_isCong,congClosure_left_adjoint,congInterior_right_adjoint,cong_fixed_iff}` | `NONE` | `CHECKED_LEAN4` | General unary signature `ops : Sig → X → X`; congruence interior/closure form an adjunction. |
| `ANM-020` | `F361`, `F337`, `F388` | `ContextualRewritingAndTapes.{restrictedKernel_isCong_iff,f361_non_concat_closed_still_cong,f337_witness_refinement_nonunique,f388_future_observation_obstruction}` | `NONE`, `P`, `P`, `P` | `CHECKED_LEAN4` | Exact condition for restricted kernel congruence plus finite separation witnesses. |
| `ANM-021` | `F389` | `ContextualRewritingAndTapes.{futureObsEq_equiv,futureObsEq_step_preserved,futureObsEq_coarsest}` | `NONE`, `P`, `P` | `CHECKED_LEAN4` | Myhill–Nerode coarseness proved via `runObs_factor` for any representation factoring both `obs` and `step`. |
| `ANM-022` | `F390`, `F391`, `F414`, `F415`, `F416`, `F483`, `CM24` | `ContextualRewritingAndTapes.{f390_endpoint_eq_not_tape_eq,ctxTapeEq_sound_rewrite,ctxTapeEq_greatest,boundary_subadditivity,cm24_boundary_indexed_opt_beats_greedy}` | `P`, `NONE`, `P`, `PQ`, `NONE` | `CHECKED_LEAN4` | `PartialTapeMonoid` congruence and `ComposableCost` triangle inequality; greedy fails `CM24` (`6` vs `3`). |

## Certified Learning and Grounded Revision

| Claim ID | Corpus IDs | Lean Module & Declaration(s) | Exact Axioms | Status | Scope Fence |
|---|---|---|---|---|---|
| `ANM-023` | `F424`, `F426`, `F431`, `F425`, `F452` | `CertifiedLearning.{unknown_shrinks,unknown_empty_iff_complete,toClassified_ofClassified,ofClassified_toClassified,finite_learning_bound}` | `NONE`, `PCQ`, `PCQ`, `NONE`, `PQ` | `CHECKED_LEAN4` | Finite strictly increasing chain bound `card(known_0) + k ≤ n`. |
| `ANM-024` | `F445`, `F449` | `CertifiedLearning.{uncommitted_join_exists_iff,certified_transition_invariant}` | `NONE`, `NONE` | `CHECKED_LEAN4` | `F449` proved over inductive reflexive-transitive closure `RStar` (replacing prior `Iff.rfl`). |
| `ANM-025` | `F427`, `F454`, `F450`, `F453` | `CertifiedLearning.{particular_transfer_sound_iff,particular_succeeds_universal_fails,transport_nonunique_not_conflict,structural_validity_not_historical_fidelity}` | `NONE` | `CHECKED_LEAN4` | Exact transfer condition plus finite separation witnesses. |
| `ANM-026` | `F451` | `CertifiedLearning.{groundedClosure_mono,f451_circular_justification_excluded,f451_alternative_proof_survives}` | `PQ`, `PQ`, `P` | `CHECKED_LEAN4` | Executable finite AND-OR justification hypergraph built on `lfpFin`. |

## Operad Applicability and Antibody Scope

| Claim ID | Corpus IDs | Lean Module & Declaration(s) | Exact Axioms | Status | Scope Fence |
|---|---|---|---|---|---|
| `ANM-027` | `F420` | `OperadsAndAntibodies.{unique_weakest_pre_iff,f420_no_unique_weakest_pre}` | `NONE`, `PQ` | `CHECKED_LEAN4` | Expressible weakest precondition fails uniqueness on `Fin 3` witness. |
| `ANM-028` | `F501`, `CM33`(a) | `OperadsAndAntibodies.{quot_left_ideal_absorbs,quot_right_ideal_absorbs,quotExec_graft_comm_left,concrete_taint_absorbs}` | `PCQ`, `PCQ`, `P`, `P` | `CHECKED_LEAN4` | Strictly type-guarded `ColouredMulticat` (`cs[i]? = some c`); see `ANM-041` for `CM33`(b)–(d). |
| `ANM-029` | `F502`, `AB168` | `OperadsAndAntibodies.{operad_antibody_conflict,antibody_not_domain_impossibility}` | `NONE` | `CHECKED_LEAN4` | 10-target `ScopedAntibody`; single-operad exclusion does not imply domain impossibility (`AB168`). |
| `ANM-030` | `F423`, `F406` | `OperadsAndAntibodies.{two_signal_sound_iff,f423_individually_unsound_jointly_sound,independent_two_signal_nonzero_fp,treg_fdp_gate_exact}` | `P`, `PQ`, `PQ`, `PQ` | `CHECKED_LEAN4` | Constructive Boolean false-positive disjointness (`F423`) and exact rational point-check `fdpLeThreshold` (`F406`). see `ANM-045` for conditional finite-ensemble bounds. |

## Structural Recognition

| Claim ID | Corpus IDs | Lean Module & Declaration(s) | Exact Axioms | Status | Scope Fence |
|---|---|---|---|---|---|
| `ANM-031` | `F482`, `F493`, `F494`, `CM22` | `StructuralRecognition.{transitive_aut_preserves_invariant,cm22_cyclic_transitive_not_full_sym}` | `NONE`, `PQ` | `CHECKED_LEAN4` | `Fin 3` cyclic rotation witness separates transitive `Aut` from full permutation symmetry. |
| `ANM-032` | `F485` | `StructuralRecognition.f485_query_lower_bound` | `PCQ` | `CHECKED_LEAN4` | Deterministic bit-query trees computing `OR_n` inspect at least `n` bits on all-zero input. |
| `ANM-033` | `F486`, `F489`, `F487` | `StructuralRecognition.{dispatch_sound_of_kernel,f489_embedding_collision_blocks,f487_span_local_not_sound}` | `PQ`, `NONE`, `NONE` | `CHECKED_LEAN4` | Executable `dispatchTable` exact iff over `Fin m`; collision corollary aligns with `Aleph.Obstruction`. |
| `ANM-034` | `CM25`, `CM26`, `F497`, `F498` | `StructuralRecognition.{cm25_nonunique_min_signatures,orthogonal2x2_det_sq_eq_one,cm26_nonunique_min_context}` | `P`, `PQ`, `PQ` | `CHECKED_LEAN4` | Concrete `Fin 4` signature sets and 2×2 integer matrices (`(1,0,0,-1)` and `(1,1,0,1)`). |
| `ANM-035` | `CM27`, `F498` | `StructuralRecognition.cm27_sparse_wire_breakeven` | `PQ` | `CHECKED_LEAN4` | Exact `QFrac` arithmetic `160 < 1250 < 3000` only; empirical LLM parameters remain `GAP-08`. |

## Compositional Solution Generation

| Claim ID | Corpus IDs | Lean Module & Declaration(s) | Exact Axioms | Status | Scope Fence |
|---|---|---|---|---|---|
| `ANM-036` | `F488`, `F500` | `CompositionalGeneration.forward_only_fails_obs_reflection` | `NONE` | `CHECKED_LEAN4` | `BilateralReduction.comp` preserves solutions and obstructions; forward-only transfer fails obstruction reflection. |
| `ANM-037` | `F503`, `F492`, `CM29` | `CompositionalGeneration.{arcConsistent_glueTree_valid,cm29_three_cycle_h1_obstruction}` | `PQ`, `P` | `CHECKED_LEAN4` | Executable acyclic `OverlapTree` gluing (`glueTree`); see `ANM-046` for supplied bounded-width decompositions. |
| `ANM-038` | `CM30`, `CM31`, `F504`, `F505` | `CompositionalGeneration.{cm30_avg_insufficient_sumcount_hom,cm31_finite_sample_underdetermined}` | `P` | `CHECKED_LEAN4` | Exact `QFrac` mean collision on `[1,5]` vs `[2,3,4]` and finite-sample divergence at `x = N`. |
| `ANM-039` | `F491`, `F506`, `F507`, `CM32` | `CompositionalGeneration.{f491_monotone_coverage,f506_revision_can_shrink_coverage,succ_only_bound,cm32_succ_vs_double}` | `NONE`, `P`, `PQ`, `PQ` | `CHECKED_LEAN4` | Concrete `CoversFrom` word semantics; `succ`-only requires `≥100` steps vs 9-step `{succ, double}` word reaching `100`. |

## Deferred / External Items

| Claim ID | Corpus IDs | Owner / Target | Status | Notes |
|---|---|---|---|---|
| `ANM-040` | Rust parity | `anomalon_v000/code/` (not created) | `DEFERRED_RUST` | Skipped per user directive (`skip rust code for now`). |
| `ANM-041` | `CM33`(b)–(d) | SymbolGame and Moscow operads scanner | `CHECKED_LEAN4_AND_PYTHON` | Canonical wire round trip, numeric sign criterion and nested comments through the registered hunter. See `GAP-05`. |
| `ANM-042` | Upstream Aleph | `fm/lean/Aleph/{0.0.0.0.3,0.0.0.0.4,0.2.3.1.5,0.8.6.1.0,0.8.6.0.2,0.3.6.1.0}.*.lean` | `EXTERNAL_OWNER_ALEPH` | Cross-referenced rather than duplicated. |


## v0.2.0 Extensions

| Claim ID | Corpus IDs | Lean Module & Declaration(s) | Exact Axioms | Status | Scope Fence |
|---|---|---|---|---|---|
| `ANM-043` | `GAP-02` | `InfiniteFixedPoints.{kleene_lfp_eq,omega_iter_misses_transfinite_lfp}` | `NONE`, `PCQ` | `CHECKED_LEAN4` | Countable continuity gives Kleene iteration. The countermodel exhibits failure under monotonicity alone. |
| `ANM-044` | `F358` | `BeliefSynthesis.{rankedAction_progress,beliefWinSure_ranked_reaches_goal}` | `PCQ`, `PCQ` | `CHECKED_LEAN4` | Finite sure-winning belief game, all feasible observation branches. |
| `ANM-045` | `F406` | `SequentialTreg.{finite_active_fdr,finite_stopped_overshoot_fdr,finite_eprocess_markov_bound,initial_support_counterexample}` | `PCQ`, `PCQ`, `PCQ`, `PQ` | `CHECKED_ON_TERMS` | Finite support and gate conditions for FDP. The e-value result uses a weighted mean assumption. |
| `ANM-046` | `F503`, `CM29` | `TreewidthGluing.{valid_prune,solveCSPBounded_spec,c4_csp_solved,k3_csp_refuted}` | `PCQ`, `PCQ`, `PCQ`, `PCQ` | `CHECKED_ON_TERMS` | Supplied bounded-width shape with running intersection and edge coverage. |
| `ANM-047` | `CM28` | `SemiThueCM28.{mem_execOneStep_iff,cm28_bounded_depth_incomplete,tm_halts_iff_stReach,cm28_semithue_reach_undecidable_of_universal,length_reducing_stReach_decidable}` | `PQ`, `PQ`, `PCQ`, `PCQ`, `PCQ` | `CHECKED_ON_TERMS` | The diagonal realization is a hypothesis of the undecidability corollary. The length-reducing fragment is decidable. |
| `ANM-048` | `CM27`, `F498` | `CorpusTailAndChannel.{cm27_parametric_breakeven_iff,cm27_stored_pilot_ratios}` | `PQ`, `PQ` | `CHECKED_LEAN4` | Positive acceptance parameters and amortization count. The seven historical records measure tokens and lexical flags. |
