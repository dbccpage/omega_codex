# Anomalon v000: Verified Finite Core, Extensions, and Obstructions

- **Version:** `0.1.0`
- **Status:** `DRAFT` (research checkpoint; not promoted)
- **AuthorityEffect:** `None.`
- **Lean Toolchain:** `Lean 4.35.0` (`leanprover/lean4:v4.35.0`, `Init`-only, zero Mathlib, `autoImplicit = false`)
- **Branch:** `anomalon/v000-formalization` (branched from `3530d12362`, containing pass-1 commit `cadf195c021cbc5bb5897ba9043978b64ba6c294`)
- **Companion Rust Crate:** Deferred per user instruction (`skip rust code for now`).
- **Companion Records:** [paper_claim_ledger.md](paper_claim_ledger.md), [paper_change_log.md](paper_change_log.md), [docs/coverage_ledger.md](docs/coverage_ledger.md), [docs/verification_receipts.md](docs/verification_receipts.md).

---

## 1. Terms, Scope, and Summary

Results in this document hold only on explicit **terms**: the shared finite carrier types, predicate assumptions, transition signatures, and exact rational arithmetic declared in `lean/AnomalonV000/`. No claim extends beyond its Lean 4.35.0 statement or implies empirical properties of physical systems or trained language models.

This v0.1.0 formalization performs four operations on the supplied Anomalon Foundations corpus (`../the_anomalon_project_foundation_question.md`, `../foundations.md`, `../foundations_file_2.md`) and the committed pass-1 artifact (`lean/001_monotone_acquisition.lean`, commit `cadf195c02`):

1. **Audits pass-1 independently**, recording 5 elaboration errors, 4 `sorryAx`-polluted theorems, and 7 Mathlib duplications without mutating the historical pass-1 files.
2. **Deduplicates against canonical Aleph owners** in `fm/lean/Aleph/` instead of re-formalizing existing obstruction, refinement, and custody lemmas.
3. **Compresses the shared machinery** into one `Init`-only core (`AnomalonV000.Core`: `BitSet n`, finite extrema, exact `QFrac` rationals, Galois polarity, and executable `lfpFin` fixed-point engine).
4. **Extends the development across all 12 requested domains** (directed/protected repair, adversarial repair, resource-bounded acquisition, generative closure, conservative extension, DDC tape semantics, contextual rewriting, certified learning, operad applicability, antibody scope, structural recognition, and compositional solution generation) together with concrete finite countermodels and executable constructions carrying correctness theorems.

### Four-Point Artifact Summary

1. **What it supports:** Under the declared finite-carrier and signature terms in Lean 4.35.0 (`Init`-only), `141` audited declarations compile with `0` errors, `0` warnings, `0` `sorryAx`, and `0` custom axioms (`35` zero-axiom, `25` `[propext]`, `49` `[propext, Quot.sound]`, `32` `[propext, Classical.choice, Quot.sound]`). The pass-1 `F305` errors are repaired, 5 thin/tautological declarations caught during review are replaced with substantive constructions/proofs, and representative finite countermodels separate the corpus's negative cases.
2. **What it does not support:** It does not establish infinite-carrier generalizations, belief-MDP synthesis algorithms beyond the 2-state blind obstruction witness (`F358`), sequential false-discovery control bounds beyond the rational point-check (`F406`), treewidth-`k` compositional gluing beyond acyclic trees (`F503`), empirical LLM channel performance (`CM27`), external code fixes (`CM33`(b)–(d)), or executable Rust parity (deferred per user instruction).
3. **Narrowest defensible claim:** `AnomalonV000` is a self-contained, `Init`-only Lean 4.35.0 library of `3,861` lines (`4,038` including `AxiomAudit.lean`) that repairs the committed pass-1 `F305` development and checks the exact finite-model statements and countermodels listed in `paper_claim_ledger.md` (`ANM-001`–`ANM-039`).
4. **Next test needed:** Implement and run the deferred offline Rust parity crate (`anomalon_v000/code/`), extend `F503` gluing from acyclic trees to bounded treewidth-`k` decompositions, and patch the three external `CM33`(b)–(d) defects in their owning repositories/directories.

---

## 2. Independent Audit of Pass-1 and Aleph Deduplication

### 2.1 Committed Pass-1 Retrieval and Audit (`task-117`)

No standalone "Antigravity" branch existed locally or on `origin`. The committed pass-1 work resides in commit `cadf195c021cbc5bb5897ba9043978b64ba6c294` (ancestor of `3530d12362`) as `001_monotone_acquisition.{lean,md}`, preserved untouched under `lean/`.

Evaluating the untouched file with monolithic `import Mathlib` timed out past 60s (`task-64`). Checking a scratch copy with narrowed imports (`Mathlib.Data.Finset.Powerset`, `Mathlib.Data.Fintype.Basic`, `Mathlib.Tactic.ByContra`) against cached Mathlib `v4.36.0` exited `1` with 5 elaboration errors:

- Line 337 (`maximal_infeasible_hit_iff_minimal_edge_complement`): `x ∉ Finset.univ \ E` passed where `x ∈ E` was expected.
- Line 366 (`minimal_edges_of_hitting_representation`): `.2` used instead of `.1` on `hRep`.
- Line 368 (`minimal_edges_of_hitting_representation`): `.1` used instead of `.2` on `hRep`.
- Line 370 (`minimal_edges_of_hitting_representation`): `rfl` used where `(univ_sdiff_sdiff_cancel E).symm` was required.
- Line 468 (`blocker_involution`): `(hDouble.2 K ⟨hKE, hEq⟩) hKHits` had type `False` where `H E` was expected (missing `False.elim`).

Those 5 errors caused `sorryAx` to appear on `minimal_edges_of_hitting_representation`, `blocker_involution`, `blocker_involution_empty_family`, and `blocker_involution_empty_edge_case`.

### 2.2 Mathlib Duplication and Aleph Crosswalk

Pass-1 redefined 7 items already present in Mathlib (`ProperSubset`, `UpwardClosed`, `Intersects`, `AreDisjoint`, `IsClutter`, copy-pasted `exists_max_card`/`exists_min_card`, and `univ_sdiff_sdiff_cancel`). Rather than pulling monolithic Mathlib into `AnomalonV000`, `Core.lean` implements a compact, executable `Init`-only `BitSet n` library with one parametric `exists_extremal_list`.

Canonical upstream owners verified under `fm/lean/Aleph/` (`Aleph.Obstruction`, `Aleph.Refinement`, `Aleph.Discovery.Pfp.{FutureTable,OperadicInterface,DetectorCustody}`, `AlephCore.{TwoRulesObstructionAlgebra,RepairMinimality,OperadAndLocalBounds,ExecutableObstructionSearch}`, `Anomalon.Interaction`) are cross-referenced in `docs/coverage_ledger.md` §4 rather than duplicated.

---

## 3. Compressed Shared Core (`AnomalonV000.Core`)

`lean/AnomalonV000/Core.lean` (558 lines) supplies four shared primitives reused across the remaining eight modules:

- **Finite subsets (`BitSet n := Fin n → Bool`):** Boolean operations, `card`, `weight`, exhaustive `allSubsets` with `mem_allSubsets`, decidable predicates (`eqb`, `subsetb`, `disjointb`, `intersectsb`), and strict cardinality/weight descent lemmas (`card_lt_of_ssubset`, `weight_lt_of_ssubset_pos`).
- **Parametric extrema:** `exists_extremal_list`, specialized to `exists_max_key` and `exists_min_key`, replacing duplicate cardinality maximization/minimization proofs.
- **Exact rationals (`QFrac`):** Integer numerator and strictly positive natural denominator with cross-multiplied `eqv`, `le`, `lt`, `add`, `mul`, `divPos`, and `le_of_mul_le`. No floating-point types occur anywhere in the development.
- **Galois polarity and executable fixed points:** Zero-axiom polarity (`galois_iff`, `perpL_closureL`, `closed_pair_iff`, covering `F308`/`F421`) and executable `lfpFin` iterating `F` `n` times from `empty`, with `lfpFin_is_fixed`, `lfpFin_least`, and `lfpFin_mono_op`. This single fixed-point engine backs `reachProtected`, `backReachProtected`, `winSure`, `genClosure`, and `groundedClosure`.

---

## 4. Acquisition, Hitting-Set Duality, and Bipolar Envelopes (`AnomalonV000.Acquisition`)

`lean/AnomalonV000/Acquisition.lean` (841 lines) repairs all pass-1 `F305` theorems with zero `sorryAx` and adds:

- **Constructive existence:** `exists_maximal_infeasible_superset_dec` removes `Classical.choice` (`[propext, Quot.sound]`).
- **Executable obstruction and CEGAR-HS routines (`F306`):** `execObstructions` (`execObstructions_iff`), `execMinCostHittingSet` (`execMinCostHittingSet_some_optimal`, `execMinCostHittingSet_none_iff`), `execCegarHS` (`execCegarHS_some_optimal`), and `cegar_strict_progress`.
- **Bipolar and weighted structure (`F367`, `F369`, `F376`):** zero-axiom `orderConvex_iff_bipolar`, `min_weight_upward_iff`, `pos_weight_argmin_iff`, and `zero_weight_argmin_countermodel` showing why strict positivity matters for argmin-to-minimal alignment.
- **Signed exclusions, coarsest repair, and Helly failure (`F356`, `F362`, `F363`, `D4`):** `signed_obstruction_representation`, `unique_coarsest_repair_iff`, `downward_iff_sub_maximal_satisfiable`, `polarity_covers_maximal_satisfiable`, and `helly3_no_common_answer`.

---

## 5. Directed, Protected, Resource-Bounded, and Adversarial Repair (`AnomalonV000.DirectedAdversarialRepair`)

`lean/AnomalonV000/DirectedAdversarialRepair.lean` (594 lines) instantiates `lfpFin` on finite directed graphs and two-player games:

- **Protected reachability lattice (`F313`, `F320`, `F340`):** `reachProtected` and `backReachProtected` yield `protected_reach_certificate_iff`, interval bracketing `protCert_bracket`, union/intersection closure, and countermodel `f340_interval_not_all_certs` (not every set inside `[I_min, I_max]` is a valid certificate).
- **Protected capability acquisition (`F315`, `F316`):** `capReachable_upward` and `protected_acquisition_iff_hits_cuts`.
- **Resource-bounded and bottleneck lifting (`F314`, `F321`, `F341`):** `boundedPath_iff_liftedPath`, `bottleneck_iff_threshold_reach`, and zero-axiom countermodel `zero_cost_lift_nonminimal`.
- **Adversarial sure-winning games (`F322`, `F358`):** `AdvGame`, controllable predecessor `cpre`, `winSure`, rank extraction `winRank`/`extractActionFrom`, exact trap duality `not_winSure_iff_advTrap`, `winning_step_has_action`, `adv_cap_mono`, `existential_not_sure_winning`, and the 2-state blind-move witness `blind_partial_obs_obstruction`.

---

## 6. Generative Closure and Conservative Extension (`AnomalonV000.GenerativeAndConservative`)

`lean/AnomalonV000/GenerativeAndConservative.lean` (343 lines) models finite hypergraph operator closure and conservative lifting:

- **Generative closure (`F353`, `F365`–`F367`, `CM43`):** `FinOp`, `genClosure` (via `lfpFin`), `invariant_escape_iff`, `maximal_invariant_reduction`, `protected_gen_orderConvex`, plus countermodels `cm43_binary_escape_not_antitone` and `f366_reachable_protection_not_universal`.
- **Conservative extension (`F355`, `F371`, `F383`, `F386`, `F387`, `F392`):** `strong_conservative_lift_word`, zero-axiom `conservative_exactness_obstruction`, exact `QFrac` lower bound `quantitative_conservative_lift_bound`, zero-axiom `model_conservative_obstruction_persists`, `forward_only_lift_phantom_countermodel`, and `atomic_macro_bypass_countermodel`.

---

## 7. Contextual Rewriting and DDC Tape Semantics (`AnomalonV000.ContextualRewritingAndTapes`)

`lean/AnomalonV000/ContextualRewritingAndTapes.lean` (376 lines) separates local observation equality from context-stable tape equivalence:

- **Congruence adjunction (`F318-S6`, `F336`, `F337`, `F346`, `F360`, `F361`):** zero-axiom `lemma_s6_contradiction`, `congInterior` and `congClosure` adjunctions (`congClosure_left_adjoint`, `congInterior_right_adjoint`, `cong_fixed_iff`), `restrictedKernel_isCong_iff`, `f361_non_concat_closed_still_cong`, and `f337_witness_refinement_nonunique`.
- **Future observation equivalence (`F388`, `F389`):** `f388_future_observation_obstruction`, `futureObsEq_equiv`, `futureObsEq_step_preserved`, and the strengthened Myhill–Nerode coarseness theorem `futureObsEq_coarsest` (via `runObs_factor`).
- **Tape congruence and boundary DP (`F390`, `F391`, `F414`–`F416`, `F483`, `CM24`):** `f390_endpoint_eq_not_tape_eq`, `PartialTapeMonoid` with `ctxTapeEq_sound_rewrite` and `ctxTapeEq_greatest`, triangle inequality `boundary_subadditivity` over `ComposableCost`/`IsMinCost`, and zero-axiom `cm24_boundary_indexed_opt_beats_greedy` (`3 < 6`).

---

## 8. Certified Learning and Grounded Revision (`AnomalonV000.CertifiedLearning`)

`lean/AnomalonV000/CertifiedLearning.lean` (270 lines) models monotone knowledge accumulation and non-circular justification withdrawal:

- **Knowledge lattice and bounds (`F424`–`F426`, `F431`, `F445`, `F452`):** `SoundKnowledge` bijection (`toClassified_ofClassified`, `ofClassified_toClassified`), `unknown_shrinks`, `unknown_empty_iff_complete`, `finite_learning_bound` (`card(known_0) + k ≤ n`), and zero-axiom `uncommitted_join_exists_iff`.
- **Certified invariants and transfer separations (`F427`, `F449`, `F450`, `F453`, `F454`):** strengthened `certified_transition_invariant` over inductive reflexive-transitive closure `RStar` (zero axioms), `particular_transfer_sound_iff`, `particular_succeeds_universal_fails`, `transport_nonunique_not_conflict`, and `structural_validity_not_historical_fidelity`.
- **Grounded AND-OR justification (`F451`):** executable `groundedClosure` (via `lfpFin`) with `groundedClosure_mono`, `f451_circular_justification_excluded`, and `f451_alternative_proof_survives`.

---

## 9. Operad Applicability and Antibody Scope (`AnomalonV000.OperadsAndAntibodies`)

`lean/AnomalonV000/OperadsAndAntibodies.lean` (252 lines) formalizes precondition non-uniqueness, type-guarded grafting, and scoped antibodies:

- **Weakest preconditions (`F420`):** zero-axiom `unique_weakest_pre_iff` and `Fin 3` countermodel `f420_no_unique_weakest_pre`.
- **Type-guarded coloured multicategories (`F501`, `CM33`(a)):** `ColouredMulticat` guards slot colour matching via `cs[i]? = some c` (addressing the `CM33`(a) defect noted in `foundations_file_2.md`). Extending with `WithNull` and two-sided ideals yields `quot_left_ideal_absorbs`, `quot_right_ideal_absorbs`, executable `quotExec_graft_comm_left`, and `concrete_taint_absorbs`.
- **Scoped antibodies and gates (`F502`, `AB168`, `F423`, `F406`):** 10-target `AntibodyTarget`/`ScopedAntibody` with `antibodyUnion` and `antibodyPullback`, `operad_antibody_conflict`, `antibody_not_domain_impossibility`, strengthened Boolean false-positive disjointness `two_signal_sound_iff` plus `f423_individually_unsound_jointly_sound`, `independent_two_signal_nonzero_fp` (`1/4 > 0`), and exact rational `treg_fdp_gate_exact` (`2/5 ≤ 2/5`, `3/6 > 2/5`).

---

## 10. Structural Recognition (`AnomalonV000.StructuralRecognition`)

`lean/AnomalonV000/StructuralRecognition.lean` (299 lines) treats symmetry hierarchies, query complexity, dispatch adequacy, and exact channel break-even arithmetic:

- **Solution shapes and symmetry (`F482`, `F493`, `F494`, `CM22`):** `SolutionShape`, `transportShape`, `transitive_aut_preserves_invariant`, and `cm22_cyclic_transitive_not_full_sym` on `Fin 3`.
- **Query lower bound (`F485`):** `f485_query_lower_bound` shows in this model that any exact deterministic `BitQueryTree n` for `OR_n` inspects at least `n` bits on the all-zero input.
- **Executable dispatch and obstructions (`F486`, `F487`, `F489`):** strengthened `dispatchTable` with exact iff `dispatch_sound_of_kernel` over `Fin m`, `f489_embedding_collision_blocks` (aligning with `Aleph.Obstruction`), and `f487_span_local_not_sound` on 2×2 integer matrices.
- **Non-uniqueness and exact break-even (`CM25`–`CM27`, `F497`, `F498`):** `cm25_nonunique_min_signatures`, strengthened `cm26_nonunique_min_context` via `orthogonal2x2_det_sq_eq_one` with integer witnesses `(1,0,0,-1)` and `(1,1,0,1)`, and exact `QFrac` comparison `cm27_sparse_wire_breakeven` (`160 < 1250 < 3000`).

---

## 11. Compositional Solution Generation (`AnomalonV000.CompositionalGeneration`)

`lean/AnomalonV000/CompositionalGeneration.lean` (311 lines) covers bilateral reductions, tree gluing, summary insufficiency, and generator divergence:

- **Bilateral reductions (`F488`, `F500`):** `BilateralReduction.comp` preserves both solutions and obstructions; `forward_only_fails_obs_reflection` separates forward-only transfer.
- **Acyclic tree gluing (`F503`, `F492`, `CM29`):** mutually inductive `ValidAssign`/`ValidChildren`, executable `glueTree`, soundness theorem `arcConsistent_glueTree_valid`, and 3-cycle pairwise-consistent countermodel `cm29_three_cycle_h1_obstruction`.
- **Failure learning and finite-sample limits (`CM30`, `CM31`, `F504`, `F505`):** `cm30_avg_insufficient_sumcount_hom` (exact `QFrac` collision at mean `3`, divergence after inserting `9`) and `cm31_finite_sample_underdetermined` for arbitrary `N`.
- **Coverage dynamics and generator separation (`F491`, `F506`, `F507`, `CM32`):** concrete `CoversFrom` word semantics giving `f491_monotone_coverage`, `f506_revision_can_shrink_coverage` (`[succ, double]` vs `[double]`), `succ_only_bound`, and `cm32_succ_vs_double` (`succ`-only requires at least `100` steps to reach `100` from `0`, while a 9-step `{succ, double}` word reaches `100`).

---

## 12. Verification Receipts and Deferred Rust Note

Full verbatim command transcripts and axiom lines appear in [docs/verification_receipts.md](docs/verification_receipts.md). Summary:

- `lean --version`: `Lean (version 4.35.0, x86_64-w64-windows-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
- `lake build`: exit `0`, `12` jobs, zero errors, zero warnings.
- `lake env lean AnomalonV000/AxiomAudit.lean`: exit `0`, `141` declarations audited (`35` zero-axiom, `25` `[propext]`, `49` `[propext, Quot.sound]`, `32` `[propext, Classical.choice, Quot.sound]`, `0` `sorryAx`, `0` custom axioms).
- Forbidden-construct scan over `AnomalonV000.lean` and the 9 library modules: `0` code hits (`7` docstring/comment lines).
- Companion offline Rust crate (`code/`): **deferred** per user instruction (`skip rust code for now`).

---

## 13. Remaining Mathematical Gaps and Next Tests

1. **Deferred Rust parity (`GAP-01`):** Build an offline zero-dependency Rust crate under `anomalon_v000/code/` mirroring `lfpFin`, CEGAR-HS, `AdvGame` `cpre`, `QFrac(i128, i128)`, boundary-indexed DP, `NullTree` ideal quotient, `glueTree`, and BFS shortest word for `CM32`.
2. **Infinite-carrier generalizations (`GAP-02`):** Lift `BitSet n` / `lfpFin` results (`F305`, `F320`, `F353`, `F451`) to complete lattices and ordinal/continuous fixed points where finite stabilization fails.
3. **Partial-observation synthesis (`GAP-03`):** Move beyond the 2-state blind-move witness (`F358`) to belief-state reachability decidability and bounded-memory policy checks.
4. **Sequential Treg control bounds (`GAP-04`):** Extend the exact rational point-check `fdpLeThreshold` (`F406`) to sequential false-discovery estimators and stopping rules.
5. **External `CM33`(b)–(d) code repairs (`GAP-05`):** Patch `PromptWire.Cochain.edgeKey` delimiter collision on `"->"`, `Margarita.classify` missing `0 ≤ phi` guard, and `hunt_antipatterns_support.py` nested block-comment parsing in their owning locations outside `anomalon_v000/`.
6. **Bounded treewidth-`k` gluing (`GAP-06`):** Generalize acyclic `OverlapTree` gluing (`F503`) to tree decompositions of width `k` with explicit cycle-obstruction witnesses generalizing `CM29`.
7. **Unformalized corpus tail (`GAP-07`):** Audit and formalize remaining items outside the sampled `F305`–`F507` subset of `foundations.md` and `foundations_file_2.md`.
8. **Empirical channel measurement (`GAP-08`):** Measure real `(L_E, T_E, p_acc(E))` values against the exact arithmetic threshold in `CM27`.

