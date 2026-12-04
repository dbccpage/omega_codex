import «004_wgoc_core»

-- WGOC-20260730 Axiom Audit. Expected axiom universe: at most
-- propext, Classical.choice, Quot.sound. No sorryAx, no new project axiom,
-- no native_decide. AuthorityEffect: None.
--
-- Every `theorem` declaration of the target is listed (auxiliary lemmas
-- included). Imported PCC-20260730 declarations are audited by that packet's
-- own audit file and are not re-listed here.

-- Setting W0 — typed probes, signature, joint congruence
#print axioms WGOC.bI_equivalence
#print axioms WGOC.bI_invariant
#print axioms WGOC.bI_eq_iInter_core
#print axioms WGOC.bI_sub_core
#print axioms WGOC.bI_eq_ker_sig
#print axioms WGOC.bI_eq_bo_jointProbe
#print axioms WGOC.bI_sub_bo
#print axioms WGOC.bo_sub_bI

-- Setting W1 — observer reconstruction (kernel, signature isomorphism)
#print axioms WGOC.qI_surjective
#print axioms WGOC.qI_eq_iff
#print axioms WGOC.qIAction_qI
#print axioms WGOC.sigbar_qI
#print axioms WGOC.sigbar_injective
#print axioms WGOC.sigbar_eq_iff
#print axioms WGOC.toIm_qI
#print axioms WGOC.toIm_injective
#print axioms WGOC.toIm_surjective
#print axioms WGOC.toIm_unique

-- Setting W1 — greatest difference-preserving equivalence, minimality
#print axioms WGOC.preserves_iff_sub
#print axioms WGOC.bI_preserves
#print axioms WGOC.preserves_sub_bI
#print axioms WGOC.greatest_preserving_unique
#print axioms WGOC.bI_is_greatest
#print axioms WGOC.bI_invariant_for_free
#print axioms WGOC.observer_minimal
#print axioms WGOC.observer_minimal_setoid
#print axioms WGOC.qI_minimal
#print axioms WGOC.observer_unique_iso
#print axioms WGOC.qI_is_minimal_rep

-- Setting W2 — contextual amplification
#print axioms WGOC.immediate_difference_separates
#print axioms WGOC.contextual_difference_separates
#print axioms WGOC.qI_eq_transports

-- Setting W4a — the boxed intersection lemma (+ lattice bookkeeping)
#print axioms WGOC.Sub.trans'
#print axioms WGOC.topRel_equivalence
#print axioms WGOC.core_iInter
#print axioms WGOC.core_inter
#print axioms WGOC.interRel_comm
#print axioms WGOC.interRel_assoc
#print axioms WGOC.interRel_idem_left
#print axioms WGOC.interRel_self
#print axioms WGOC.interRel_congr
#print axioms WGOC.core_congr

-- Setting W3 — the canonical witness update
#print axioms WGOC.witnessUpdate_equivalence
#print axioms WGOC.witnessUpdate_invariant
#print axioms WGOC.witnessUpdate_sub
#print axioms WGOC.witnessUpdate_sub_core
#print axioms WGOC.witnessUpdate_strict

-- Setting W4 — normal form, commutation, idempotence, order independence
#print axioms WGOC.witnessUpdate_normal_form_invariant
#print axioms WGOC.witnessUpdate_normal_form
#print axioms WGOC.witnessUpdate_two
#print axioms WGOC.witnessUpdate_comm
#print axioms WGOC.witnessUpdate_idem
#print axioms WGOC.updateFold_eq_foldNF
#print axioms WGOC.updateFold_mem_congr
#print axioms WGOC.topRel_invariant
#print axioms WGOC.updateFold_complete_eq_bI
#print axioms WGOC.witnessUpdate_bI_fixed

-- Setting W5 — finite convergence and its attained instance
#print axioms WGOC.reps_grow
#print axioms WGOC.strict_chain_bound
#print axioms WGOC.complete_nodup_length_unique
#print axioms WGOC.reps_transversal_exact
#print axioms WGOC.topRel_reps_length
#print axioms WGOC.Chain3.E_equivalence
#print axioms WGOC.Chain3.xs_complete
#print axioms WGOC.Chain3.k0_eq_one
#print axioms WGOC.Chain3.descending
#print axioms WGOC.Chain3.strict
#print axioms WGOC.Chain3.bound_attained
#print axioms WGOC.Chain3.no_further_refinement

-- Setting W6 — faithfulness boundary
#print axioms WGOC.bI_eq_diagonal_iff
#print axioms WGOC.qI_injective_iff
#print axioms WGOC.empty_probes_collapse
#print axioms WGOC.empty_probes_qI_collapse
#print axioms WGOC.empty_probes_subsingleton
#print axioms WGOC.const_probes_collapse
#print axioms WGOC.const_probes_subsingleton
#print axioms WGOC.not_faithful_of_unseparated

-- Setting NG — the bare-difference no-go
#print axioms WGOC.NoGo.core_trivial
#print axioms WGOC.NoGo.sep_E1
#print axioms WGOC.NoGo.sep_E2
#print axioms WGOC.NoGo.E1_maximal
#print axioms WGOC.NoGo.E2_maximal
#print axioms WGOC.NoGo.not_sub_E1_E2
#print axioms WGOC.NoGo.not_sub_E2_E1
#print axioms WGOC.NoGo.E1_ne_E2
#print axioms WGOC.NoGo.no_greatest_separator
#print axioms WGOC.NoGo.E1_two_classes
#print axioms WGOC.NoGo.E2_two_classes
#print axioms WGOC.NoGo.typed_bI_eq_E1
#print axioms WGOC.NoGo.typed_probe_restores_canonical
#print axioms WGOC.NoGo.typed_excludes_E2
#print axioms WGOC.NoGo.typed_selects_E1_among_bare

-- NGg (round 2) — the outcome type does not select the observer
#print axioms WGOC.NoGo.NGg.typed2_bI_eq_E2
#print axioms WGOC.NoGo.NGg.typed2_restores_canonical
#print axioms WGOC.NoGo.NGg.typed2_excludes_E1
#print axioms WGOC.NoGo.NGg.outcome_type_does_not_select
#print axioms WGOC.NoGo.NGg.unnamed_state_placement_selects

-- Fin2Boundary (round 2) — the no-go is not universal
#print axioms WGOC.NoGo.Fin2Boundary.sep_D2
#print axioms WGOC.NoGo.Fin2Boundary.greatest_D2
#print axioms WGOC.NoGo.Fin2Boundary.exists_greatest_on_two
#print axioms WGOC.NoGo.Fin2Boundary.unique_solution_on_two

-- Setting AF — claim factorization / local representational admissibility
#print axioms WGOC.claimBar_qI
#print axioms WGOC.stable_iff_factors
#print axioms WGOC.factor_unique
#print axioms WGOC.not_stable_iff_witness
#print axioms WGOC.witness_of_not_stable
#print axioms WGOC.stable_comp
#print axioms WGOC.probe_stable
#print axioms WGOC.sig_stable

-- W2c — mechanized amplification instance
#print axioms WGOC.Amp3.agree_now
#print axioms WGOC.Amp3.differ_later
#print axioms WGOC.Amp3.amplified
#print axioms WGOC.Amp3.states_distinct
#print axioms WGOC.Amp3.separating
#print axioms WGOC.Amp3.faithful
#print axioms WGOC.Amp3.every_claim_stable

-- AFb — a claim that genuinely fails to factor
#print axioms WGOC.UnstableClaim.observer_identifies
#print axioms WGOC.UnstableClaim.f_not_stable
#print axioms WGOC.UnstableClaim.f_no_factor
#print axioms WGOC.UnstableClaim.probe_factors

-- ROUND 3 — §A: W5c-c, the strict-transition budget of an actual fold run
#print axioms WGOC.reps_congr
#print axioms WGOC.reps_length_le_of_sub
#print axioms WGOC.reps_mono_range
#print axioms WGOC.strict_enum_bound
#print axioms WGOC.strict_enum_le_card
#print axioms WGOC.foldChain_zero
#print axioms WGOC.updateFold_equivalence
#print axioms WGOC.foldChain_equivalence
#print axioms WGOC.mem_take_mono
#print axioms WGOC.foldChain_sub
#print axioms WGOC.fold_strict_steps_bound

-- ROUND 3 — §C: NGd at general scope
#print axioms WGOC.GeneralNoGo.pairRel_equivalence
#print axioms WGOC.GeneralNoGo.pairRel_pair
#print axioms WGOC.GeneralNoGo.pairRel_not_pair
#print axioms WGOC.GeneralNoGo.no_greatest_of_three
#print axioms WGOC.GeneralNoGo.no_greatest_fin
#print axioms WGOC.GeneralNoGo.exists_greatest_of_two
#print axioms WGOC.GeneralNoGo.bare_difference_dichotomy

-- ROUND 3 — §D: NGg at general scope
#print axioms WGOC.GeneralNGg.outcome_type_does_not_select_general

-- ROUND 3 — §B: W5b sharpness at every carrier size
#print axioms WGOC.GeneralSharp.finList_length
#print axioms WGOC.GeneralSharp.finList_complete
#print axioms WGOC.GeneralSharp.peel_equivalence
#print axioms WGOC.GeneralSharp.peel_zero
#print axioms WGOC.GeneralSharp.peel_sub
#print axioms WGOC.GeneralSharp.peel_strict
#print axioms WGOC.GeneralSharp.bound_attained_general
#print axioms WGOC.GeneralSharp.bound_attained_consistent

-- ROUND 4 — W1a AFg as theorem + W1c structural non-properties
#print axioms WGOC.stable_total_iff_faithful
#print axioms WGOC.stable_of_faithful
#print axioms WGOC.not_stable_under_precomp
#print axioms WGOC.not_stable_across_observers

-- ROUND 4 — W5 (a) arbitrary-seed pair budget (class-count claim stays retracted)
-- private auxiliaries listed so the audit remains a strict theorem bijection
#print axioms WGOC.filter_le_of_imp
#print axioms WGOC.filter_le_length
#print axioms WGOC.relatedPairCount_of_sub
#print axioms WGOC.relatedPairCount_le_sq
#print axioms WGOC.count_drop_budget
#print axioms WGOC.strict_pair_budget
#print axioms WGOC.strict_pair_budget_fin3
#print axioms WGOC.relatedPairCount_total_fin3
#print axioms WGOC.relatedPairCount_diag_fin3
#print axioms WGOC.strict_total_to_diag_fin3
#print axioms WGOC.sub_diag_total
