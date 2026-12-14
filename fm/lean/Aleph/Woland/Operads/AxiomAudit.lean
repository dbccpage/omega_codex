import Init
import Aleph.Woland.Operads.Colours
import Aleph.Woland.Operads.Planar
import Aleph.Woland.Operads.Subcolours
import Aleph.Woland.Operads.Polarized
import Aleph.Woland.Operads.WolandSwarm

/-!
# Complete Axiom Census (`#print axioms`) Across `Aleph.Woland.Operads.*`

AuthorityEffect: None.
GenesisEffect: None.
authorized_by: None.

Verifies that every exported theorem across `Colours`, `Planar`, `Subcolours`,
`Polarized`, and `WolandSwarm` depends exclusively on Lean core axioms
(`propext`, `Quot.sound` at most) with ZERO `sorryAx`, ZERO custom axioms,
and ZERO `Classical.choice`.
-/

namespace Aleph.Woland.Operads.AxiomAudit

-- Colours.lean
#print axioms Aleph.Woland.Operads.allColours_length
#print axioms Aleph.Woland.Operads.allColours_nodup
#print axioms Aleph.Woland.Operads.colour_mem_allColours
#print axioms Aleph.Woland.Operads.colour_string_roundtrip
#print axioms Aleph.Woland.Operads.colour_fromString_rejects_open
#print axioms Aleph.Woland.Operads.allSwarmWings_length
#print axioms Aleph.Woland.Operads.swarmWing_mem_all
#print axioms Aleph.Woland.Operads.allDdcOps_length
#print axioms Aleph.Woland.Operads.allDdcOps_nodup
#print axioms Aleph.Woland.Operads.ddcOp_mem_all
#print axioms Aleph.Woland.Operads.ddcOp_letter_roundtrip
#print axioms Aleph.Woland.Operads.ddcOp_rejects_cp
#print axioms Aleph.Woland.Operads.estateHostSeatList_length
#print axioms Aleph.Woland.Operads.terms_combine_assoc
#print axioms Aleph.Woland.Operads.mkReceipt_on_terms
#print axioms Aleph.Woland.Operads.receipt_non_authority

-- Planar.lean
#print axioms Aleph.Woland.Operads.opWellFormedBool_iff
#print axioms Aleph.Woland.Operads.identityOp_arity
#print axioms Aleph.Woland.Operads.identityOp_output
#print axioms Aleph.Woland.Operads.identityOp_wellFormed
#print axioms Aleph.Woland.Operads.identity_not_spoofed_by_name
#print axioms Aleph.Woland.Operads.wellTypedBool_iff
#print axioms Aleph.Woland.Operads.identityTree_wellTyped
#print axioms Aleph.Woland.Operads.graftAt_leaf_left
#print axioms Aleph.Woland.Operads.graftAt_leaf_right
#print axioms Aleph.Woland.Operads.graftAt_output
#print axioms Aleph.Woland.Operads.graftAt_wellTyped
#print axioms Aleph.Woland.Operads.graftAt_leaves
#print axioms Aleph.Woland.Operads.graftAt_leaves_length
#print axioms Aleph.Woland.Operads.graftAt_some_of_valid
#print axioms Aleph.Woland.Operads.graftAt_wellTyped_and_boundary
#print axioms Aleph.Woland.Operads.graftAt_none_of_oob
#print axioms Aleph.Woland.Operads.graftAt_none_of_mismatch
#print axioms Aleph.Woland.Operads.graftAt_seq_assoc_bind
#print axioms Aleph.Woland.Operads.graftAt_seq_assoc
#print axioms Aleph.Woland.Operads.graftAt_par_assoc
#print axioms Aleph.Woland.Operads.normalize_left_unit
#print axioms Aleph.Woland.Operads.normalize_graftAt_left_unit
#print axioms Aleph.Woland.Operads.normalize_graftAt_right_unit
#print axioms Aleph.Woland.Operads.normalize_preserves_wellTyped
#print axioms Aleph.Woland.Operads.normalize_idempotent
#print axioms Aleph.Woland.Operads.composeAt_ok_sound
#print axioms Aleph.Woland.Operads.mem_treeOps_graftAt
#print axioms Aleph.Woland.Operads.antiOp_subject_preservation
#print axioms Aleph.Woland.Operads.antiOp_findings_monotone
#print axioms Aleph.Woland.Operads.screenTree_fail_closed
#print axioms Aleph.Woland.Operads.graftAt_refusal_monotone_inner
#print axioms Aleph.Woland.Operads.graftAt_refusal_monotone_outer
#print axioms Aleph.Woland.Operads.graftAt_preserves_slice
#print axioms Aleph.Woland.Operads.graftAt_preserves_wings
#print axioms Aleph.Woland.Operads.ExactRat.add_nonpos
#print axioms Aleph.Woland.Operads.somaticDecay_le_self
#print axioms Aleph.Woland.Operads.treeDeltaPhi_graftAt
#print axioms Aleph.Woland.Operads.graftAt_preserves_contractive
#print axioms Aleph.Woland.Operads.treeDeltaPhi_nonpos_of_ops
#print axioms Aleph.Woland.Operads.treg_downgrades_above_threshold
#print axioms Aleph.Woland.Operads.treg_sample_floor_guard
#print axioms Aleph.Woland.Operads.treg_exact_boundary_no_downgrade
#print axioms Aleph.Woland.Operads.treg_protected_gate_immune
#print axioms Aleph.Woland.Operads.treg_boundary_witnesses
#print axioms Aleph.Woland.Operads.emitOpReceipt_non_authority
#print axioms Aleph.Woland.Operads.emitTreeReceipt_non_authority
#print axioms Aleph.Woland.Operads.grafted_tree_receipt_non_authority
#print axioms Aleph.Woland.Operads.emitTregReceipt_non_authority

-- Subcolours.lean (specifically verifying ZERO Classical.choice on par_assoc!)
#print axioms Aleph.Woland.Operads.Subcolours.allSubColours_length
#print axioms Aleph.Woland.Operads.Subcolours.subColour_mem_all
#print axioms Aleph.Woland.Operads.Subcolours.refines_iff_erase
#print axioms Aleph.Woland.Operads.Subcolours.erase_collapses_swap
#print axioms Aleph.Woland.Operads.Subcolours.swap_is_distinct
#print axioms Aleph.Woland.Operads.Subcolours.port_swap_is_distinct
#print axioms Aleph.Woland.Operads.Subcolours.graftAt_output
#print axioms Aleph.Woland.Operads.Subcolours.graftAt_leaves
#print axioms Aleph.Woland.Operads.Subcolours.graftAt_leaves_length
#print axioms Aleph.Woland.Operads.Subcolours.subGraftAt_seq_assoc
#print axioms Aleph.Woland.Operads.Subcolours.graftAt_par_assoc
#print axioms Aleph.Woland.Operads.Subcolours.graftChildren_par_assoc
#print axioms Aleph.Woland.Operads.Subcolours.subGraftAt_par_assoc
#print axioms Aleph.Woland.Operads.Subcolours.eraseTree_output
#print axioms Aleph.Woland.Operads.Subcolours.eraseTree_leaves
#print axioms Aleph.Woland.Operads.Subcolours.eraseTree_preserves_wellTyped
#print axioms Aleph.Woland.Operads.Subcolours.eraseTree_preserves_graftAt
#print axioms Aleph.Woland.Operads.Subcolours.eraseTree_preserves_seq_assoc
#print axioms Aleph.Woland.Operads.Subcolours.eraseTree_preserves_par_assoc
#print axioms Aleph.Woland.Operads.Subcolours.allFacetAxes_length
#print axioms Aleph.Woland.Operads.Subcolours.allFacetAxes_nodup
#print axioms Aleph.Woland.Operads.Subcolours.executable_requires_held_terms

-- Polarized.lean (`OP-19` 4-polarity core)
#print axioms Aleph.Woland.Operads.Polarized.allPolarity4_length
#print axioms Aleph.Woland.Operads.Polarized.allPolarity4_nodup
#print axioms Aleph.Woland.Operads.Polarized.polarity4_mem_all
#print axioms Aleph.Woland.Operads.Polarized.toBinary_constructive
#print axioms Aleph.Woland.Operads.Polarized.toBinary_interrogative
#print axioms Aleph.Woland.Operads.Polarized.toBinary_corrective
#print axioms Aleph.Woland.Operads.Polarized.toBinary_gate
#print axioms Aleph.Woland.Operads.Polarized.polarity4_detection_repair_orthogonal
#print axioms Aleph.Woland.Operads.Polarized.graftGuard_rejects_global_slot
#print axioms Aleph.Woland.Operads.Polarized.graftGuard_rejects_non_interrogative
#print axioms Aleph.Woland.Operads.Polarized.dualControlPassedBool_iff
#print axioms Aleph.Woland.Operads.Polarized.interrogative_preserves_subject
#print axioms Aleph.Woland.Operads.Polarized.findingMonotonicity_interrogative_append
#print axioms Aleph.Woland.Operads.Polarized.corrective_preserves_subject_and_findings
#print axioms Aleph.Woland.Operads.Polarized.findingMonotonicity_historical_across_repair
#print axioms Aleph.Woland.Operads.Polarized.findingMonotonicity_active_without_resolution
#print axioms Aleph.Woland.Operads.Polarized.repairStep_refused_retains_all_active
#print axioms Aleph.Woland.Operads.Polarized.gate4_non_authority
#print axioms Aleph.Woland.Operads.Polarized.gate4_refuses_when_findings_nonempty

-- WolandSwarm.lean
#print axioms Aleph.Woland.Operads.WolandSwarm.allPortNames_length
#print axioms Aleph.Woland.Operads.WolandSwarm.allRoutingTerminals_length
#print axioms Aleph.Woland.Operads.WolandSwarm.budgetCeiling_withinBool_iff
#print axioms Aleph.Woland.Operads.WolandSwarm.narrowsBool_iff
#print axioms Aleph.Woland.Operads.WolandSwarm.narrows_refl
#print axioms Aleph.Woland.Operads.WolandSwarm.narrows_trans
#print axioms Aleph.Woland.Operads.WolandSwarm.graftAt_preserves_ports
#print axioms Aleph.Woland.Operads.WolandSwarm.graftAt_preserves_specialization
#print axioms Aleph.Woland.Operads.WolandSwarm.narrowing_preserves_tree_specialization
#print axioms Aleph.Woland.Operads.WolandSwarm.selectOperandsChecked_sound
#print axioms Aleph.Woland.Operads.WolandSwarm.selectOperandsChecked_refuses_unpromoted_head
#print axioms Aleph.Woland.Operads.WolandSwarm.twoSignalScreen_both_quarantines
#print axioms Aleph.Woland.Operads.WolandSwarm.twoSignalScreen_signal2_alone_collapses
#print axioms Aleph.Woland.Operads.WolandSwarm.twoSignalScreen_non_independent_collapses
#print axioms Aleph.Woland.Operads.WolandSwarm.twoSignalScreen_clean_allows_diagnostic
#print axioms Aleph.Woland.Operads.WolandSwarm.twoSignalScreen_non_authority
#print axioms Aleph.Woland.Operads.WolandSwarm.workflowQuotient_idempotent_collapse
#print axioms Aleph.Woland.Operads.WolandSwarm.workflowQuotient_non_idempotent_kept
#print axioms Aleph.Woland.Operads.WolandSwarm.workflowQuotient_preserves_order
#print axioms Aleph.Woland.Operads.WolandSwarm.reduceStages_idem
#print axioms Aleph.Woland.Operads.WolandSwarm.reduceStages_preserves_portsMatch
#print axioms Aleph.Woland.Operads.WolandSwarm.gateIdeal_two_sided_left
#print axioms Aleph.Woland.Operads.WolandSwarm.gateIdeal_two_sided_right
#print axioms Aleph.Woland.Operads.WolandSwarm.gateIdeal_preserves_hasNonIdentityOp
#print axioms Aleph.Woland.Operads.WolandSwarm.identityTree_outside_gateIdeal
#print axioms Aleph.Woland.Operads.WolandSwarm.InputPerm.id_comp
#print axioms Aleph.Woland.Operads.WolandSwarm.InputPerm.comp_id
#print axioms Aleph.Woland.Operads.WolandSwarm.InputPerm.comp_assoc
#print axioms Aleph.Woland.Operads.WolandSwarm.InputPerm.inv_comp
#print axioms Aleph.Woland.Operads.WolandSwarm.InputPerm.comp_inv
#print axioms Aleph.Woland.Operads.WolandSwarm.routeInputs_lookup
#print axioms Aleph.Woland.Operads.WolandSwarm.graftPerm_inner_slot
#print axioms Aleph.Woland.Operads.WolandSwarm.graftPerm_outer_prefix
#print axioms Aleph.Woland.Operads.WolandSwarm.graftReindexed_equivariant_and_wellTyped
#print axioms Aleph.Woland.Operads.WolandSwarm.graftReindexed_seq_assoc_planar
#print axioms Aleph.Woland.Operads.WolandSwarm.graftReindexed_par_assoc_planar
#print axioms Aleph.Woland.Operads.WolandSwarm.perm201_routes_abc
#print axioms Aleph.Woland.Operads.WolandSwarm.demandStep_eq_prior_iff
#print axioms Aleph.Woland.Operads.WolandSwarm.host_effect_is_none
#print axioms Aleph.Woland.Operads.WolandSwarm.no_kernel_host
#print axioms Aleph.Woland.Operads.WolandSwarm.xrx_host_differs_from_build
#print axioms Aleph.Woland.Operads.WolandSwarm.runHost_holds_on

end Aleph.Woland.Operads.AxiomAudit
