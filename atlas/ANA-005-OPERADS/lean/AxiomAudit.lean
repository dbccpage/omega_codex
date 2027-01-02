import Init
import OmegaEngine.Moscow.Operads
import Ana054Operads.Crosswalk
import Ana054Operads.PlanarGraftSystem
import Ana054Operads.SymmetricOperadSpec
import Ana054Operads.WorkflowSkeleton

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

-- Workflow skeletons (operads_workflows review; see
-- `docs/operads_workflows_skeleton_digest.md`). Track A was verified in
-- isolation on this VM (Lean 4.35.0, exit 0, axioms `[propext]` for all
-- four theorems, in a copy of the file without the PlanarGraftSystem
-- import and without Track B); the full file, including Track B, was
-- NOT kernel-checked here — `Ana054Operads.PlanarGraftSystem` is not on
-- this VM's `LEAN_PATH`. Do not read these lines as a completed audit.
#print axioms WorkflowOutcome.seq_refused_left
#print axioms WorkflowOutcome.seq_refused_right
#print axioms WorkflowOutcome.seq_never_promotes_unknown_to_absence
#print axioms WorkflowOutcome.seq_assoc
#print axioms guardedGraft_none_of_guard_false
#print axioms guardedGraft_output

-- Owner theorems underneath (reference; also censused by the owners' own
-- `OmegaEngine.Moscow.Operads.AxiomAudit`, 148 `#print axioms` commands).
#print axioms OmegaEngine.Moscow.Operads.graftAt_seq_assoc
#print axioms OmegaEngine.Moscow.Operads.graftAt_par_assoc
#print axioms OmegaEngine.Moscow.Operads.normalize_graftAt_left_unit
#print axioms OmegaEngine.Moscow.Operads.normalize_graftAt_right_unit
#print axioms OmegaEngine.Moscow.Operads.Subcolours.eraseTree_preserves_graftAt
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.graftReindexed_equivariant_and_wellTyped
