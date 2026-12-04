import «004_cgoc_core»

-- CGOC-20260730 Axiom Audit. Expected axiom universe: at most
-- propext, Classical.choice, Quot.sound. No sorryAx, no new project axiom,
-- no native_decide. AuthorityEffect: None.
--
-- Every `theorem` declaration of the target is listed (auxiliary lemmas
-- included). Imported PCC-20260730 / WGOC-20260730 declarations are audited
-- by those packets' own audit files and are not re-listed here.

-- Setting G0 — congruence toolkit
#print axioms CGOC.witnessUpdate_congr
#print axioms CGOC.updateFold_congr
#print axioms CGOC.strictAt_congr
#print axioms CGOC.not_strictAt_iff
#print axioms CGOC.not_saturated_iff_exists_strictAt
#print axioms CGOC.properSub_iff_strictAt
#print axioms CGOC.witnessUpdate_preserves_bI_lower
#print axioms CGOC.updateFold_preserves_bI_lower

-- Setting G1 — Progress-or-Terminal
#print axioms CGOC.saturated_sub_bI
#print axioms CGOC.bI_saturated
#print axioms CGOC.terminal_iff_target
#print axioms CGOC.residual_yields_strict_witness
#print axioms CGOC.progress_or_terminal
#print axioms CGOC.terminal_excludes_progress

-- Setting G2 — compression and the intrinsic strict budget
#print axioms CGOC.compress_nil
#print axioms CGOC.compress_cons_of_strict
#print axioms CGOC.compress_cons_of_not_strict
#print axioms CGOC.AllStrict_congr
#print axioms CGOC.compress_congr
#print axioms CGOC.compress_allStrict
#print axioms CGOC.compress_preserves_endpoint
#print axioms CGOC.compress_eq_of_allStrict
#print axioms CGOC.compress_idem
#print axioms CGOC.repeat_not_strict
#print axioms CGOC.compress_cons_cons_repeat
#print axioms CGOC.compress_length_le
#print axioms CGOC.allStrict_length_bound
#print axioms CGOC.allStrict_length_bound'
#print axioms CGOC.fold_compressed_run_bound
#print axioms CGOC.raw_fold_compression
#print axioms CGOC.compress_complete_reaches_bI

-- Setting G3 — adaptive runs
#print axioms CGOC.adaptRun_zero
#print axioms CGOC.adaptRun_succ_of_saturated
#print axioms CGOC.adaptRun_succ_of_not_saturated
#print axioms CGOC.adaptTrace_succ_of_saturated
#print axioms CGOC.adaptTrace_succ_of_not_saturated
#print axioms CGOC.greedySelector_progressive
#print axioms CGOC.progressive_exists
#print axioms CGOC.adaptRun_equivalence
#print axioms CGOC.adaptRun_bI_lower
#print axioms CGOC.adaptRun_sub_succ
#print axioms CGOC.adaptRun_saturated_stable
#print axioms CGOC.updateFold_append
#print axioms CGOC.AllStrict_append
#print axioms CGOC.adaptRun_eq_fold
#print axioms CGOC.adaptTrace_length_of_no_saturation
#print axioms CGOC.adaptTrace_allStrict
#print axioms CGOC.adaptive_reaches_target
#print axioms CGOC.saturated_endpoints_agree
#print axioms CGOC.adaptive_endpoints_agree
#print axioms CGOC.separating_saturated_eq_diagonal

-- Setting G4 — the Galois closure and relative terminality
#print axioms CGOC.galois
#print axioms CGOC.bS_antitone
#print axioms CGOC.Theory_antitone
#print axioms CGOC.bS_equivalence
#print axioms CGOC.bS_invariant
#print axioms CGOC.bS_univ_eq_bI
#print axioms CGOC.cl_extensive
#print axioms CGOC.cl_mono
#print axioms CGOC.bS_cl_eq
#print axioms CGOC.cl_idem
#print axioms CGOC.adding_probe_is_noop
#print axioms CGOC.saturatedOn_sub_bS
#print axioms CGOC.bS_saturatedOn
#print axioms CGOC.terminal_iff_target_rel
#print axioms CGOC.saturated_iff_saturatedOn_univ

-- Mandatory adversarial gate T1–T15
#print axioms CGOC.Tests.T1_generic_no_go
#print axioms CGOC.Tests.d2_separating
#print axioms CGOC.Tests.d2_bI_diag
#print axioms CGOC.Tests.mem_tf
#print axioms CGOC.Tests.T2_terminal_at_target
#print axioms CGOC.Tests.T2_strict_at_top
#print axioms CGOC.Tests.T2_not_terminal_at_top
#print axioms CGOC.Tests.T2_top_not_target
#print axioms CGOC.Tests.eNow_contains_bI
#print axioms CGOC.Tests.eNow_12
#print axioms CGOC.Tests.eNow_no_immediate_witness
#print axioms CGOC.Tests.T3_contextual_witness
#print axioms CGOC.Tests.T3_via_generic
#print axioms CGOC.Tests.T4_witness_strict
#print axioms CGOC.Tests.T5_fold_reaches_target
#print axioms CGOC.Tests.T5_adaptive_reaches_target
#print axioms CGOC.Tests.T6_orders_agree
#print axioms CGOC.Tests.T6_runB_eq_target
#print axioms CGOC.Tests.T6_runA_sub
#print axioms CGOC.Tests.T6_runB_sub
#print axioms CGOC.Tests.T6_via_g3g
#print axioms CGOC.Tests.strict_next_false
#print axioms CGOC.Tests.T7_compress_computed
#print axioms CGOC.Tests.T7_bound_attained
#print axioms CGOC.Tests.T8_compress_raw4
#print axioms CGOC.Tests.T8_endpoint_preserved
#print axioms CGOC.Tests.T9_repeats_contribute_nothing
#print axioms CGOC.Tests.T10_empty_terminal_nonfaithful
#print axioms CGOC.Tests.T10_const_terminal_nonfaithful
#print axioms CGOC.Tests.T11_separating_terminates_at_equality
#print axioms CGOC.Tests.T12_E1_saturated_own
#print axioms CGOC.Tests.T12_E1_not_saturated_other
#print axioms CGOC.Tests.T12_E2_saturated_own
#print axioms CGOC.Tests.T12_E2_not_saturated_other
#print axioms CGOC.Tests.T12_relative_targets_differ
#print axioms CGOC.Tests.T12_incomplete_universe_terminates_nonfaithful
#print axioms CGOC.Tests.T12_adding_pi2_not_noop
#print axioms CGOC.Tests.T13_no_run_below_target
#print axioms CGOC.Tests.T14_none_does_not_certify_saturation
#print axioms CGOC.Tests.T14_refuted
#print axioms CGOC.Tests.T15a_reversed_sub_mutation_fails
#print axioms CGOC.Tests.T15b_context_free_mutation_fails
#print axioms CGOC.Tests.T15c_raw_length_mutation_fails
#print axioms CGOC.Tests.T15c_strict_count_obeys
#print axioms CGOC.Tests.bAll_eq_diag
#print axioms CGOC.Tests.T15d_all_functions_mutation_fails
