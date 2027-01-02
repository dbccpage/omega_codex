import Init
import OmegaEngine.Moscow.Operads
import Crosswalk
import PlanarGraftSystem
import SymmetricOperadSpec
import Foundations

/-!
# ANA-054-OPERADS — axiom audit for the staged Lean glue

AuthorityEffect: None. authorized_by: None.

`#print axioms` for every theorem added by the crosswalk, for the graft-system
instance, and (for reference) for the owner theorems the crosswalk checks rest
on. Target footprint: ⊆ {propext, Quot.sound}; no `sorryAx`, no custom axioms,
no `Classical.choice`. The spec module adds no theorems, so there is nothing
of its to audit — that absence is the fence.
-/

open Ana054Operads

-- Crosswalk checks (proof term = the named owner declaration in each case).
#print axioms Crosswalk.check_colour_cardinality
#print axioms Crosswalk.check_arity_def
#print axioms Crosswalk.check_wellformed_bool_iff
#print axioms Crosswalk.check_terms_combine_assoc
#print axioms Crosswalk.check_identity_arity
#print axioms Crosswalk.check_identity_output
#print axioms Crosswalk.check_identity_wellformed
#print axioms Crosswalk.check_identity_not_spoofed
#print axioms Crosswalk.check_graft_leaf_left
#print axioms Crosswalk.check_graft_leaf_right
#print axioms Crosswalk.check_graft_output
#print axioms Crosswalk.check_graft_none_of_oob
#print axioms Crosswalk.check_graft_none_of_mismatch
#print axioms Crosswalk.check_composeAt_ok_sound
#print axioms Crosswalk.check_graft_seq_assoc
#print axioms Crosswalk.check_graft_par_assoc
#print axioms Crosswalk.check_normalize_left_unit
#print axioms Crosswalk.check_normalize_graft_left_unit
#print axioms Crosswalk.check_normalize_graft_right_unit
#print axioms Crosswalk.check_refines_iff_erase
#print axioms Crosswalk.check_erase_preserves_graft
#print axioms Crosswalk.check_erase_preserves_seq_assoc
#print axioms Crosswalk.check_erase_preserves_par_assoc
#print axioms Crosswalk.check_inputperm_id_comp
#print axioms Crosswalk.check_inputperm_comp_id
#print axioms Crosswalk.check_inputperm_comp_assoc
#print axioms Crosswalk.check_inputperm_inv_comp
#print axioms Crosswalk.check_inputperm_comp_inv
#print axioms Crosswalk.check_routeInputs_id
#print axioms Crosswalk.check_routeInputs_comp
#print axioms Crosswalk.check_graftReindexed_equivariant
#print axioms Crosswalk.check_graftReindexed_seq_assoc
#print axioms Crosswalk.check_graftReindexed_par_assoc

-- The instantiated planar graft system.
#print axioms moscowPlanarGraftSystem

-- Owner theorems underneath (reference; also censused by the owners' own
-- `OmegaEngine.Moscow.Operads.AxiomAudit`, 148 `#print axioms` commands).
#print axioms OmegaEngine.Moscow.Operads.graftAt_seq_assoc
#print axioms OmegaEngine.Moscow.Operads.graftAt_par_assoc
#print axioms OmegaEngine.Moscow.Operads.normalize_graftAt_left_unit
#print axioms OmegaEngine.Moscow.Operads.normalize_graftAt_right_unit
#print axioms OmegaEngine.Moscow.Operads.Subcolours.eraseTree_preserves_graftAt
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.graftReindexed_equivariant_and_wellTyped

-- Foundational theorems and finite countermodels (ANA-005-OPERADS).
#print axioms Foundations.skill_apply_sound
#print axioms Foundations.skill_compose_wellTyped
#print axioms Foundations.invariant_preserved_under_composition
#print axioms Foundations.planar_compose_sound
#print axioms Foundations.planar_graft_preserves_slice_and_contractive
#print axioms Foundations.skillApprox_locally_sound
#print axioms Foundations.skillExactCertify_locally_sound
#print axioms Foundations.hidden_intermediate_obligation_breaks_composite
#print axioms Foundations.local_valid_rules_globally_incompatible
#print axioms Foundations.local_valid_trees_violate_global_slice
#print axioms Foundations.claimRefutation_refutes_universal
#print axioms Foundations.rule_violation_vs_refutation_distinct
#print axioms Foundations.detection_does_not_imply_repair
#print axioms Foundations.admissible_repair_non_unique
#print axioms Foundations.antipattern_context_dependent
#print axioms Foundations.anti_helpful_composition_nonempty_countermodel
#print axioms Foundations.anti_involution_and_removal_countermodels
#print axioms Foundations.faithful_repr_transfers_witness
#print axioms Foundations.faithful_subcolour_erasure_preserves_graft
#print axioms Foundations.lossy_repr_breaks_witness_transfer
#print axioms Foundations.antibody_two_signal_and_treg_scoping
#print axioms Foundations.cannot_admit_without_independent_verification
#print axioms Foundations.consensus_fixture_pr_insufficient_witness
#print axioms Foundations.admitted_always_authority_none
