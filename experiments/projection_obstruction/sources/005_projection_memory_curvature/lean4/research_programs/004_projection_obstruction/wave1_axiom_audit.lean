import «004_wave1_core»

-- WAVE1-20260731 Axiom Audit.
-- Expected: ⊆ {propext, Classical.choice, Quot.sound}. No sorryAx.
-- AuthorityEffect: None.

-- Track A — coreflection
#print axioms Wave1.core_galois_invariant
#print axioms Wave1.core_projects_invariant
#print axioms Wave1.core_sub_of_galois
#print axioms Wave1.sub_core_of_invariant_of_galois
#print axioms Wave1.core_mono_of_galois
#print axioms Wave1.core_idem_of_galois
#print axioms Wave1.core_not_preserve_join

-- Track B — Obs/Cl Galois
#print axioms Wave1.obs_cl_galois
#print axioms Wave1.cl_eq_Cl_Obs
#print axioms Wave1.cl_extensive'
#print axioms Wave1.cl_mono'
#print axioms Wave1.cl_idem'
#print axioms Wave1.cl_fixed_iff
#print axioms Wave1.claim_stable_iff_sub_bI
#print axioms Wave1.Obs_univ_eq_bI
#print axioms Wave1.faithful_claim_side_degenerate
#print axioms Wave1.total_stable_iff_faithful_wave1
