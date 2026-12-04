import «004_pcc_core»

-- PCC-20260730 Axiom Audit. Expected axiom universe: at most
-- propext, Classical.choice, Quot.sound. No sorryAx, no new project axiom,
-- no native_decide. AuthorityEffect: None.

-- Setting A — contextual congruence (incl. relation infrastructure)
#print axioms PCC.Sub.refl
#print axioms PCC.RelEq.symm'
#print axioms PCC.RelEq.trans'
#print axioms PCC.core_equivalence
#print axioms PCC.core_sub
#print axioms PCC.core_invariant
#print axioms PCC.sub_core_of_invariant
#print axioms PCC.core_mono
#print axioms PCC.core_idem
#print axioms PCC.core_fixed_iff
#print axioms PCC.core_top
#print axioms PCC.core_top_eq

-- Setting B — quotient, action descent, observation
#print axioms PCC.kerF_equivalence
#print axioms PCC.cmk_surjective
#print axioms PCC.cmk_eq_iff
#print axioms PCC.qAct_cmk
#print axioms PCC.qAct_one
#print axioms PCC.qAct_mul
#print axioms PCC.bo_equivalence
#print axioms PCC.qmk_surjective
#print axioms PCC.obar_qmk
#print axioms PCC.qo_eq_iff
#print axioms PCC.qoAction_qmk

-- Setting B — adequacy, universal property, uniqueness
#print axioms PCC.descends_invariant
#print axioms PCC.factors_sub
#print axioms PCC.invariant_descends
#print axioms PCC.sub_factors
#print axioms PCC.adequate_iff
#print axioms PCC.adequate_ker_sub_bo
#print axioms PCC.universal_factor
#print axioms PCC.minimal_iso
#print axioms PCC.iso_equivariant
#print axioms PCC.iso_obs
#print axioms PCC.qo_minimal_adequate

-- Setting C — returning projection obstruction
#print axioms PCC.witness_no_reduced
#print axioms PCC.invariant_no_witness
#print axioms PCC.descends_iff_no_witness
#print axioms PCC.coreProj_surjective
#print axioms PCC.coreProj_refines
#print axioms PCC.coreProj_descends
#print axioms PCC.coreProj_ker
#print axioms PCC.refinement_ker_sub_core
#print axioms PCC.invariant_refinement_factors

-- Setting D — helpers and counting kernel
#print axioms PCC.not_forall'
#print axioms PCC.exists_least
#print axioms PCC.length_pos_of_mem
#print axioms PCC.del_length
#print axioms PCC.mem_del
#print axioms PCC.length_le_of_inj_on
#print axioms PCC.length_lt_of_inj_on_missing
#print axioms PCC.reps_length_le
#print axioms PCC.reps_subset
#print axioms PCC.reps_covers
#print axioms PCC.reps_related_eq
#print axioms PCC.reps_pairwiseNe
#print axioms PCC.reps_length_lt_of_proper

-- Setting D — words, chain, bounds, witnesses, algorithm
#print axioms PCC.run_append
#print axioms PCC.coreW_eq_core_freeMon
#print axioms PCC.rseq_sub_seed
#print axioms PCC.rseq_equivalence
#print axioms PCC.rseq_succ_sub
#print axioms PCC.rseq_iff_words
#print axioms PCC.coreW_sub_rseq
#print axioms PCC.coreW_iff_all_rseq
#print axioms PCC.wdchain_eq_rseq
#print axioms PCC.rseq_stable_add
#print axioms PCC.rseq_stable_ge
#print axioms PCC.rseq_stable_eq_coreW
#print axioms PCC.rseq_stabilizes_master
#print axioms PCC.rseq_stab_card_sub_one
#print axioms PCC.rseq_stab_card_sub_two
#print axioms PCC.shortest_witness
#print axioms PCC.shortest_witness_bound
#print axioms PCC.shortest_witness_bound_sub_two
#print axioms PCC.classAt_mem
#print axioms PCC.partitionAt_complete
#print axioms PCC.relEq_of_ball
#print axioms PCC.minimal_card

-- Setting E — representation-stable causal effect
#print axioms PCC.effective_iff_not_bo
#print axioms PCC.effective_iff_qmk_ne
#print axioms PCC.effective_distinguishes
#print axioms PCC.subsingleton_no_effective

-- Setting F — PO-000 bridge
#print axioms PCC.surj_of_section
#print axioms PCC.descends_iff_invariant_section
#print axioms PCC.tbar_realizes
#print axioms PCC.tbar_one
#print axioms PCC.tbar_mul
#print axioms PCC.tbar_unique
#print axioms PCC.witness_refutes_descent
#print axioms PCC.defect_refutes_descent
#print axioms PCC.iterate_add
#print axioms PCC.Clamp3.sec_section
#print axioms PCC.Clamp3.iterate_zero_fix
#print axioms PCC.Clamp3.iterate_one
#print axioms PCC.Clamp3.tbar_true
#print axioms PCC.Clamp3.tbar_false_zero
#print axioms PCC.Clamp3.tbar_false_succ
#print axioms PCC.Clamp3.zero_defect
#print axioms PCC.Clamp3.not_invariant
#print axioms PCC.Clamp3.no_descent
#print axioms PCC.FiberFlip.iterate_fst
#print axioms PCC.FiberFlip.motion
#print axioms PCC.FiberFlip.invariant
#print axioms PCC.FiberFlip.descends
#print axioms PCC.FiberFlip.no_witness

-- Counterexamples
#print axioms PCC.const_obs_subsingleton
#print axioms PCC.qo_nonempty
#print axioms PCC.CE1Swap.motion
#print axioms PCC.CE1Swap.collapsed
#print axioms PCC.no_surj_of_subsingleton
#print axioms PCC.CE2Observer.two_classes
#print axioms PCC.CE2Observer.not_isomorphic
#print axioms PCC.no_witness_on_two
#print axioms PCC.no_witness_bool
#print axioms PCC.three_state_witness_exists
#print axioms PCC.Chain4.unitList_complete
#print axioms PCC.Chain4.xs4_complete
#print axioms PCC.Chain4.level1_merges
#print axioms PCC.Chain4.level2_separates
#print axioms PCC.Chain4.not_stable_at_one
#print axioms PCC.Chain4.stable_at_two
#print axioms PCC.Chain4.core_at_two
#print axioms PCC.Chain4.not_core_at_one
#print axioms PCC.two_carrier_stab
