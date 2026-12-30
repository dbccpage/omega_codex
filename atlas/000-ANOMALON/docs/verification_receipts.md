# Anomalon v000 Verification Receipts

**AuthorityEffect:** None.
**Package:** now `atlas/000-ANOMALON/lean4/`, modules without the `AnomalonV000.` prefix. Recorded runs below use the paths of their time, first `atlas/000-ANOMALON/anomalon_v000/` (recorded runs used `experiments/.0_project_anomalon_codename_woland/anomalon_v000/`)
**Branch:** `anomalon/v000-formalization`
**Base pass-1 commit:** `cadf195c021cbc5bb5897ba9043978b64ba6c294` (2026-12-28)
**Rust companion crate:** Deferred per user instruction (`skip rust code for now`); no `code/` crate created or executed in this pass.

---

## Receipt 1: Independent Audit of Pass-1 (`001_monotone_acquisition.lean`)

- **Source file audited (left untouched as historical evidence):** `lean/001_monotone_acquisition.lean` (602 lines, from commit `cadf195c021cbc5bb5897ba9043978b64ba6c294`).
- **Method (`task-117`):** Untouched file with monolithic `import Mathlib` timed out past 60s (`task-64`, canceled). A scratch copy replacing only line 1 `import Mathlib` with `import Mathlib.Data.Finset.Powerset`, `import Mathlib.Data.Fintype.Basic`, and `import Mathlib.Tactic.ByContra` was checked via `lake env lean` under the cached Mathlib `v4.36.0` package in `fm/lean/Math/MUB`.
- **Exit code:** `1` (5 elaboration errors).
- **Exact defects observed:**
  1. Line 337 (`maximal_infeasible_hit_iff_minimal_edge_complement`): `hxE : x ∉ Finset.univ \ E` passed where `x ∈ E` was required.
  2. Line 366 (`minimal_edges_of_hitting_representation`): `(hRep (Finset.univ \ E)).2` used where `.1` was required (`hRep : F B ↔ Hits H B`).
  3. Line 368 (`minimal_edges_of_hitting_representation`): `(hRep N).1` used where `.2` was required.
  4. Line 370 (`minimal_edges_of_hitting_representation`): `rfl` supplied where `(univ_sdiff_sdiff_cancel E).symm` was required (`E = Finset.univ \ (Finset.univ \ E)`).
  5. Line 468 (`blocker_involution`): `(hDouble.2 K ⟨hKE, hEq⟩) hKHits` had type `False` where `H E` was required (missing `False.elim`).
- **Downstream axiom pollution in pass-1 audit:** Four audited declarations (`minimal_edges_of_hitting_representation`, `blocker_involution`, `blocker_involution_empty_family`, `blocker_involution_empty_edge_case`) carried `sorryAx` as a result of those elaboration errors. All 12 audited declarations carried `[propext, Classical.choice, Quot.sound]`.
- **Pass-1 resolution:** Left `lean/001_monotone_acquisition.{lean,md}` unmodified; replaced and compressed the development in the hermetic `Init`-only package `lean/AnomalonV000/`.

---

## Receipt 2: Hermetic `AnomalonV000` Lean 4.35.0 Build

- **Working directory:** `experiments/.0_project_anomalon_codename_woland/anomalon_v000/lean`
- **Toolchain (`lean --version`):**
  `Lean (version 4.35.0, x86_64-w64-windows-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`
- **Dependencies:** Pure Lean core (`Init` only). Zero Mathlib. `autoImplicit = false` in `lakefile.toml`.
- **Command:** `lake build`
- **Exit code:** `0` (`Build completed successfully (12 jobs).`, zero errors, zero warnings).
- **Module inventory (line counts on disk):**
  - `AnomalonV000.lean`: 17 lines (root aggregator)
  - `AnomalonV000/Core.lean`: 558 lines
  - `AnomalonV000/Acquisition.lean`: 841 lines
  - `AnomalonV000/DirectedAdversarialRepair.lean`: 594 lines
  - `AnomalonV000/GenerativeAndConservative.lean`: 343 lines
  - `AnomalonV000/ContextualRewritingAndTapes.lean`: 376 lines
  - `AnomalonV000/CertifiedLearning.lean`: 270 lines
  - `AnomalonV000/OperadsAndAntibodies.lean`: 252 lines
  - `AnomalonV000/StructuralRecognition.lean`: 299 lines
  - `AnomalonV000/CompositionalGeneration.lean`: 311 lines
  - `AnomalonV000/AxiomAudit.lean`: 177 lines (axiom reporter)
  - Total library lines (excluding `AxiomAudit.lean`): `3,861` lines; including `AxiomAudit.lean`: `4,038` lines.

---

## Receipt 3: Full Axiom Audit (`AnomalonV000/AxiomAudit.lean`)

- **Command:** `lake env lean AnomalonV000/AxiomAudit.lean`
- **Exit code:** `0`
- **Total declarations audited:** `141`
- **Axiom distribution (exact grouped counts):**
  - No axioms (`does not depend on any axioms`): `35`
  - `[propext]`: `25`
  - `[propext, Quot.sound]`: `49`
  - `[propext, Classical.choice, Quot.sound]`: `32`
  - `sorryAx` / `native_decide` / `unsafe` / custom axioms: `0`

### Verbatim Axiom Audit Lines

```text
'AnomalonV000.Core.BitSet.compl_compl' depends on axioms: [propext, Quot.sound]
'AnomalonV000.Core.BitSet.mem_allSubsets' depends on axioms: [propext, Quot.sound]
'AnomalonV000.Core.BitSet.card_lt_of_ssubset' depends on axioms: [propext, Quot.sound]
'AnomalonV000.Core.BitSet.weight_lt_of_ssubset_pos' depends on axioms: [propext, Quot.sound]
'AnomalonV000.Core.exists_max_key' depends on axioms: [propext]
'AnomalonV000.Core.exists_min_key' depends on axioms: [propext]
'AnomalonV000.Core.QFrac.le_of_mul_le' depends on axioms: [propext]
'AnomalonV000.Core.galois_iff' does not depend on any axioms
'AnomalonV000.Core.perpL_closureL' does not depend on any axioms
'AnomalonV000.Core.closed_pair_iff' does not depend on any axioms
'AnomalonV000.Core.lfpFin_is_fixed' depends on axioms: [propext, Quot.sound]
'AnomalonV000.Core.lfpFin_least' does not depend on any axioms
'AnomalonV000.Core.lfpFin_mono_op' depends on axioms: [propext, Quot.sound]
'AnomalonV000.Acquisition.exists_maximal_infeasible_superset' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.exists_maximal_infeasible_superset_dec' depends on axioms: [propext, Quot.sound]
'AnomalonV000.Acquisition.exists_maximal_satisfiable_superset' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.maximal_infeasible_antichain' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.feasible_iff_hits_obstructions' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.obstruction_hypergraph_is_clutter' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.maximal_infeasible_iff_minimal_obstruction_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.minimal_obstruction_iff_exists_maximal_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.maximal_infeasible_hit_iff_minimal_edge_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.minimal_edges_of_hitting_representation' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.minimal_representation_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.exists_minimal_hitting_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.hits_blocker_iff_contains_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.blocker_is_clutter' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.blocker_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.blocker_involution_empty_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.blocker_involution_empty_edge_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.minimal_feasible_iff_minimal_transversal' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.hitting_representation_iff_upward' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.nonmonotone_example_has_no_hitting_representation' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.execObstructions_iff' depends on axioms: [propext, Quot.sound]
'AnomalonV000.Acquisition.execMinCostHittingSet_some_optimal' depends on axioms: [propext, Quot.sound]
'AnomalonV000.Acquisition.execMinCostHittingSet_none_iff' depends on axioms: [propext, Quot.sound]
'AnomalonV000.Acquisition.execCegarHS_some_optimal' depends on axioms: [propext, Quot.sound]
'AnomalonV000.Acquisition.cegar_strict_progress' depends on axioms: [propext, Quot.sound]
'AnomalonV000.Acquisition.orderConvex_iff_bipolar' does not depend on any axioms
'AnomalonV000.Acquisition.min_weight_upward_iff' depends on axioms: [propext, Quot.sound]
'AnomalonV000.Acquisition.pos_weight_argmin_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.zero_weight_argmin_countermodel' depends on axioms: [propext, Quot.sound]
'AnomalonV000.Acquisition.signed_obstruction_representation' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.unique_coarsest_repair_iff' depends on axioms: [propext, Quot.sound]
'AnomalonV000.Acquisition.helly3_no_common_answer' depends on axioms: [propext, Quot.sound]
'AnomalonV000.Acquisition.downward_iff_sub_maximal_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.Acquisition.polarity_covers_maximal_satisfiable' depends on axioms: [propext]
'AnomalonV000.DirectedAdversarialRepair.protected_reach_certificate_iff' depends on axioms: [propext, Quot.sound]
'AnomalonV000.DirectedAdversarialRepair.protCert_subset_Imax' depends on axioms: [propext, Quot.sound]
'AnomalonV000.DirectedAdversarialRepair.protCert_bracket' depends on axioms: [propext, Quot.sound]
'AnomalonV000.DirectedAdversarialRepair.protCert_union_closed' depends on axioms: [propext]
'AnomalonV000.DirectedAdversarialRepair.protCert_inter_closed' depends on axioms: [propext]
'AnomalonV000.DirectedAdversarialRepair.f340_interval_not_all_certs' depends on axioms: [propext, Quot.sound]
'AnomalonV000.DirectedAdversarialRepair.capReachable_upward' depends on axioms: [propext, Quot.sound]
'AnomalonV000.DirectedAdversarialRepair.protected_acquisition_iff_hits_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.DirectedAdversarialRepair.boundedPath_iff_liftedPath' depends on axioms: [propext, Quot.sound]
'AnomalonV000.DirectedAdversarialRepair.bottleneck_iff_threshold_reach' depends on axioms: [propext, Quot.sound]
'AnomalonV000.DirectedAdversarialRepair.zero_cost_lift_nonminimal' does not depend on any axioms
'AnomalonV000.DirectedAdversarialRepair.not_winSure_iff_advTrap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.DirectedAdversarialRepair.winning_step_has_action' depends on axioms: [propext, Quot.sound]
'AnomalonV000.DirectedAdversarialRepair.adv_cap_mono' depends on axioms: [propext, Quot.sound]
'AnomalonV000.DirectedAdversarialRepair.existential_not_sure_winning' depends on axioms: [propext, Quot.sound]
'AnomalonV000.DirectedAdversarialRepair.blind_partial_obs_obstruction' depends on axioms: [propext, Quot.sound]
'AnomalonV000.GenerativeAndConservative.genClosure_contains_L' depends on axioms: [propext, Quot.sound]
'AnomalonV000.GenerativeAndConservative.genClosure_closed' depends on axioms: [propext, Quot.sound]
'AnomalonV000.GenerativeAndConservative.genClosure_least' depends on axioms: [propext]
'AnomalonV000.GenerativeAndConservative.genClosure_mono_ops' depends on axioms: [propext, Quot.sound]
'AnomalonV000.GenerativeAndConservative.invariant_escape_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.GenerativeAndConservative.maximal_invariant_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.GenerativeAndConservative.cm43_binary_escape_not_antitone' depends on axioms: [propext, Quot.sound]
'AnomalonV000.GenerativeAndConservative.f366_reachable_protection_not_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.GenerativeAndConservative.protected_gen_orderConvex' depends on axioms: [propext, Quot.sound]
'AnomalonV000.GenerativeAndConservative.strong_conservative_lift_word' depends on axioms: [propext]
'AnomalonV000.GenerativeAndConservative.forward_only_lift_phantom_countermodel' does not depend on any axioms
'AnomalonV000.GenerativeAndConservative.conservative_exactness_obstruction' does not depend on any axioms
'AnomalonV000.GenerativeAndConservative.quantitative_conservative_lift_bound' depends on axioms: [propext]
'AnomalonV000.GenerativeAndConservative.model_conservative_obstruction_persists' does not depend on any axioms
'AnomalonV000.GenerativeAndConservative.atomic_macro_bypass_countermodel' depends on axioms: [propext, Quot.sound]
'AnomalonV000.ContextualRewritingAndTapes.lemma_s6_contradiction' does not depend on any axioms
'AnomalonV000.ContextualRewritingAndTapes.congInterior_isCong' does not depend on any axioms
'AnomalonV000.ContextualRewritingAndTapes.congClosure_isCong' does not depend on any axioms
'AnomalonV000.ContextualRewritingAndTapes.congClosure_left_adjoint' does not depend on any axioms
'AnomalonV000.ContextualRewritingAndTapes.congInterior_right_adjoint' does not depend on any axioms
'AnomalonV000.ContextualRewritingAndTapes.cong_fixed_iff' does not depend on any axioms
'AnomalonV000.ContextualRewritingAndTapes.restrictedKernel_isCong_iff' does not depend on any axioms
'AnomalonV000.ContextualRewritingAndTapes.f361_non_concat_closed_still_cong' depends on axioms: [propext]
'AnomalonV000.ContextualRewritingAndTapes.f337_witness_refinement_nonunique' depends on axioms: [propext]
'AnomalonV000.ContextualRewritingAndTapes.f388_future_observation_obstruction' depends on axioms: [propext]
'AnomalonV000.ContextualRewritingAndTapes.futureObsEq_equiv' does not depend on any axioms
'AnomalonV000.ContextualRewritingAndTapes.futureObsEq_step_preserved' depends on axioms: [propext]
'AnomalonV000.ContextualRewritingAndTapes.futureObsEq_coarsest' depends on axioms: [propext]
'AnomalonV000.ContextualRewritingAndTapes.f390_endpoint_eq_not_tape_eq' depends on axioms: [propext]
'AnomalonV000.ContextualRewritingAndTapes.ctxTapeEq_sound_rewrite' does not depend on any axioms
'AnomalonV000.ContextualRewritingAndTapes.ctxTapeEq_greatest' depends on axioms: [propext]
'AnomalonV000.ContextualRewritingAndTapes.boundary_subadditivity' depends on axioms: [propext, Quot.sound]
'AnomalonV000.ContextualRewritingAndTapes.cm24_boundary_indexed_opt_beats_greedy' does not depend on any axioms
'AnomalonV000.CertifiedLearning.unknown_shrinks' does not depend on any axioms
'AnomalonV000.CertifiedLearning.unknown_empty_iff_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.CertifiedLearning.toClassified_ofClassified' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.CertifiedLearning.ofClassified_toClassified' does not depend on any axioms
'AnomalonV000.CertifiedLearning.finite_learning_bound' depends on axioms: [propext, Quot.sound]
'AnomalonV000.CertifiedLearning.uncommitted_join_exists_iff' does not depend on any axioms
'AnomalonV000.CertifiedLearning.certified_transition_invariant' does not depend on any axioms
'AnomalonV000.CertifiedLearning.particular_transfer_sound_iff' does not depend on any axioms
'AnomalonV000.CertifiedLearning.particular_succeeds_universal_fails' does not depend on any axioms
'AnomalonV000.CertifiedLearning.transport_nonunique_not_conflict' does not depend on any axioms
'AnomalonV000.CertifiedLearning.structural_validity_not_historical_fidelity' does not depend on any axioms
'AnomalonV000.CertifiedLearning.groundedClosure_mono' depends on axioms: [propext, Quot.sound]
'AnomalonV000.CertifiedLearning.f451_circular_justification_excluded' depends on axioms: [propext, Quot.sound]
'AnomalonV000.CertifiedLearning.f451_alternative_proof_survives' depends on axioms: [propext]
'AnomalonV000.OperadsAndAntibodies.unique_weakest_pre_iff' does not depend on any axioms
'AnomalonV000.OperadsAndAntibodies.f420_no_unique_weakest_pre' depends on axioms: [propext, Quot.sound]
'AnomalonV000.OperadsAndAntibodies.quot_left_ideal_absorbs' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.OperadsAndAntibodies.quot_right_ideal_absorbs' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.OperadsAndAntibodies.quotExec_graft_comm_left' depends on axioms: [propext]
'AnomalonV000.OperadsAndAntibodies.concrete_taint_absorbs' depends on axioms: [propext]
'AnomalonV000.OperadsAndAntibodies.operad_antibody_conflict' does not depend on any axioms
'AnomalonV000.OperadsAndAntibodies.antibody_not_domain_impossibility' does not depend on any axioms
'AnomalonV000.OperadsAndAntibodies.two_signal_sound_iff' depends on axioms: [propext]
'AnomalonV000.OperadsAndAntibodies.f423_individually_unsound_jointly_sound' depends on axioms: [propext, Quot.sound]
'AnomalonV000.OperadsAndAntibodies.independent_two_signal_nonzero_fp' depends on axioms: [propext, Quot.sound]
'AnomalonV000.OperadsAndAntibodies.treg_fdp_gate_exact' depends on axioms: [propext, Quot.sound]
'AnomalonV000.StructuralRecognition.transitive_aut_preserves_invariant' does not depend on any axioms
'AnomalonV000.StructuralRecognition.cm22_cyclic_transitive_not_full_sym' depends on axioms: [propext, Quot.sound]
'AnomalonV000.StructuralRecognition.f485_query_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnomalonV000.StructuralRecognition.dispatch_sound_of_kernel' depends on axioms: [propext, Quot.sound]
'AnomalonV000.StructuralRecognition.f489_embedding_collision_blocks' does not depend on any axioms
'AnomalonV000.StructuralRecognition.f487_span_local_not_sound' does not depend on any axioms
'AnomalonV000.StructuralRecognition.cm25_nonunique_min_signatures' depends on axioms: [propext]
'AnomalonV000.StructuralRecognition.orthogonal2x2_det_sq_eq_one' depends on axioms: [propext, Quot.sound]
'AnomalonV000.StructuralRecognition.cm26_nonunique_min_context' depends on axioms: [propext, Quot.sound]
'AnomalonV000.StructuralRecognition.cm27_sparse_wire_breakeven' depends on axioms: [propext, Quot.sound]
'AnomalonV000.CompositionalGeneration.forward_only_fails_obs_reflection' does not depend on any axioms
'AnomalonV000.CompositionalGeneration.arcConsistent_glueTree_valid' depends on axioms: [propext, Quot.sound]
'AnomalonV000.CompositionalGeneration.cm29_three_cycle_h1_obstruction' depends on axioms: [propext]
'AnomalonV000.CompositionalGeneration.cm30_avg_insufficient_sumcount_hom' depends on axioms: [propext]
'AnomalonV000.CompositionalGeneration.cm31_finite_sample_underdetermined' depends on axioms: [propext]
'AnomalonV000.CompositionalGeneration.f491_monotone_coverage' does not depend on any axioms
'AnomalonV000.CompositionalGeneration.f506_revision_can_shrink_coverage' depends on axioms: [propext]
'AnomalonV000.CompositionalGeneration.succ_only_bound' depends on axioms: [propext, Quot.sound]
'AnomalonV000.CompositionalGeneration.cm32_succ_vs_double' depends on axioms: [propext, Quot.sound]
```

---

## Receipt 4: Forbidden-Construct Scan (`AnomalonV000`)

- **Pattern:** `\b(sorry|admit|axiom|native_decide|unsafe)\b|import Mathlib`
- **Scope:** `AnomalonV000.lean` plus all 9 library modules under `lean/AnomalonV000/` (`FILES=10`, excluding `AxiomAudit.lean`).
- **Code hits:** `0`
- **Docstring/prose hits (7 lines, all non-code comments):**
  - `AnomalonV000.lean:14` (header stating zero Mathlib/sorry/admit/axioms/native_decide)
  - `Acquisition.lean:9, 10, 15` (header comment)
  - `Core.lean:9, 10` (header comment)
  - `OperadsAndAntibodies.lean:222` (docstring phrase `"admit a false positive"`)

---

## Receipt 5: Claim Hygiene & Terms Scan

- **Scope:** All 5 markdown deliverables (`paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`, `docs/coverage_ledger.md`, `docs/verification_receipts.md`).
- **Forbidden hype pattern:** `\b(proves|guarantees|mathematically verifies|fundamentally|true intelligence|impossible|universal|flawless|perfectly|clearly|obviously|simply|merely|weaponized)\b`
- **Forbidden terms pattern:** `\b(presupposition|presuppositions|first principles|transcendental|admission)\b`
- **Result:** `HYPE_HITS=0`, `TERMS_HITS=0`.

## Receipt 6. v0.2.0 Integration

- `lake build AnomalonV000 AnomalonV000.AxiomAudit` with Lean 4.35.0 on x86-64 Linux completed all 23 jobs. The audit reported 370 declarations. The reported dependencies were limited to `propext`, `Classical.choice`, and `Quot.sound`. The solver cases exercise a constrained default outside the domain and an empty domain with an isolated variable.
- Standalone `lean SymbolGame.lean` succeeded with nine existing linter warnings.
- The focused Moscow operads Python run passed 230 tests. It included the nested Lean comment scanner, host skill entry points, and the six test files named by the OEOP trace workflow. All 189 Git-tracked host symlinks in the Linux checkout resolved.
- Collecting the migrated operads suite reported 62 errors, all in test files that also failed collection on the comparison base `b7e7b1e629f094e58b9c0f7d4aa029a44096e47a`. The base reported 66 collection errors. Existing missing packages and repository-root assumptions remain.
- The seven historical CM27 records matched the digests at the [pinned source revision](https://github.com/dbccpage/anomalon/tree/c1960e8cd5256aed9303aa5979f33b69a45f313f/omega_engine_atlas/coda_atlas/prompts/pilots). The [coverage ledger](coverage_ledger.md#cm27-historical-pilot-receipt) records the recomputed data and the scope of the lexical flags.

## Receipt 7. Audit 001

Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib v4.35.0 on x86-64 Linux, 2026-12-30.

| Command | Exit | Result |
|---|---:|---|
| `lake build` in `lean4` | 0 | 60 jobs |
| `lake build` in `lean4/mathlib` | 0 | 9072 jobs, Mathlib from its cache |
| `lake env lean AxiomAudit.lean` | 0 | 370 declarations, no `sorryAx` |
| `lake env lean CheckClaims.lean`, `CheckDuplicates.lean` | 0 | no errors |
| `StatementCensus.lean` on the core modules | 1 | the six known declarations of AUD-001, AUD-006 and AUD-007 |
| `lean4_anti_pattern_auditor.py --package lean4 --check` | 0 | no findings |
| `pytest` on the scanner, statement shape, roster and catalogue tests | 0 | 32 passed |

The build results of Receipts 1 to 6 are kept as recorded. The [audit](audit_001.md) has the census and the AlephIR runs.

## Receipt 8. Corrections from the review of audit 001

Same toolchain, 2026-12-30, after two theorems and one definition were added to `AuditRepairs.lean`.

| Command | Exit | Result |
|---|---:|---|
| `lake build` in `lean4` | 0 | 60 jobs; the two new theorems use only `propext` and `Quot.sound` |
| `lake env lean AxiomAudit.lean` | 0 | 370 declarations, no `sorryAx` |
| `lake env lean CheckClaims.lean`, `CheckDuplicates.lean` | 0 | no errors |
| `StatementCensus.lean` on the core modules | 1 | the same six declarations as in Receipt 7 |
| `lean4_anti_pattern_auditor.py --package --check` on `lean4` and `lean4/mathlib` | 0 | no findings |
| `pytest` on the scanner, statement shape, roster and catalogue tests | 0 | 48 passed |

`lean4/mathlib` was not rebuilt, since it does not import `AuditRepairs.lean`.
