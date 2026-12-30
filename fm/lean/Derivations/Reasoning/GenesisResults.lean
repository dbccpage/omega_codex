import Derivation.Apartness
import Derivation.Attachment
import Derivation.Bridge
import Aleph.«0.4.4.0.29.Composing»
import Derivation.Constitution
import Derivation.ContactKernel
import Derivation.ControllerCategory
import Derivation.EndogenousFidelityGenerator
import Derivation.Horizon
import Derivation.InterpreterBoundary
import Derivation.LadderGeneral
import Derivation.NoOutside
import Derivation.PresentationNaturality
import Derivation.Refusal
import Derivation.RefusalFrontier
import Derivation.RenamingStructure
import Derivation.WeightProfile

namespace Reasoning.AgentFour.GenesisResults

-- OWE-4914
theorem orientations_same_apartness : type_of% @Apartness.orientations_same_apartness :=
  @Apartness.orientations_same_apartness
theorem orientations_differ : type_of% @Apartness.orientations_differ :=
  @Apartness.orientations_differ
theorem clos_oriented_iff : type_of% @Apartness.clos_oriented_iff :=
  @Apartness.clos_oriented_iff
theorem oriented_family_trivial : type_of% @Apartness.oriented_family_trivial :=
  @Apartness.oriented_family_trivial

-- OWE-4915
theorem single_token_carrier_bound : type_of% @Bridge.single_token_carrier_bound :=
  @Bridge.single_token_carrier_bound
theorem no_admitForm_no_forms : type_of% @Bridge.no_admitForm_no_forms :=
  @Bridge.no_admitForm_no_forms
theorem no_forms_no_witness : type_of% @Bridge.no_forms_no_witness :=
  @Bridge.no_forms_no_witness
theorem order_visible_to_metatheory : type_of% @Bridge.order_visible_to_metatheory :=
  @Bridge.order_visible_to_metatheory
theorem order_erased_at_object_level : type_of% @Bridge.order_erased_at_object_level :=
  @Bridge.order_erased_at_object_level

-- OWE-4916
theorem composition_may_fail : type_of% @Composing.composition_may_fail :=
  @Composing.composition_may_fail
theorem composite_may_be_nonunique : type_of% @Composing.composite_may_be_nonunique :=
  @Composing.composite_may_be_nonunique
theorem skew_not_relAssoc : type_of% @Composing.skew_not_relAssoc :=
  @Composing.skew_not_relAssoc

-- OWE-4917
theorem driver_reproduces_tower : type_of% @Constitution.driver_reproduces_tower :=
  @Constitution.driver_reproduces_tower
theorem allDescs_length : type_of% @Constitution.allDescs_length :=
  @Constitution.allDescs_length
theorem allDescs_complete : type_of% @Constitution.allDescs_complete :=
  @Constitution.allDescs_complete

-- OWE-4917
theorem worldAt_spec : type_of% @Horizon.worldAt_spec :=
  @Horizon.worldAt_spec
theorem interp_budget_bound : type_of% @Horizon.interp_budget_bound :=
  @Horizon.interp_budget_bound

-- OWE-4918
theorem kernel_from_obs_iff_pair : type_of% @ContactKernel.kernel_from_obs_iff_pair :=
  @ContactKernel.kernel_from_obs_iff_pair
theorem pair_choice_not_unique : type_of% @ContactKernel.pair_choice_not_unique :=
  @ContactKernel.pair_choice_not_unique
theorem kernel_no_terminal_collector : type_of% @ContactKernel.kernel_no_terminal_collector :=
  @ContactKernel.kernel_no_terminal_collector

-- OWE-4919
theorem fidelity_equivalence (N : FidelityClosure.TranslationNetwork) :
    Equivalence (FidelityClosure.FidelityRel N) :=
  (FidelityClosure.fidelitySetoid N).iseqv
theorem admitted_step_has_fidelity_path : type_of% @EndogenousFidelityGenerator.admitted_step_has_fidelity_path :=
  @EndogenousFidelityGenerator.admitted_step_has_fidelity_path
theorem fidelity_is_least_equivalence_containing_admitted_steps : type_of% @EndogenousFidelityGenerator.fidelity_is_least_equivalence_containing_admitted_steps :=
  @EndogenousFidelityGenerator.fidelity_is_least_equivalence_containing_admitted_steps
theorem no_coherent_path_retains_multiplicity : type_of% @EndogenousFidelityGenerator.no_coherent_path_retains_multiplicity :=
  @EndogenousFidelityGenerator.no_coherent_path_retains_multiplicity

-- OWE-4921
theorem family_missed : type_of% @InterpreterBoundary.family_missed :=
  @InterpreterBoundary.family_missed
theorem i5_boundary_is_A : type_of% @InterpreterBoundary.i5_boundary_is_A :=
  @InterpreterBoundary.i5_boundary_is_A
theorem i5_boundary_is_F : type_of% @InterpreterBoundary.i5_boundary_is_F :=
  @InterpreterBoundary.i5_boundary_is_F

-- OWE-4922
theorem uniform_guarded_filler : type_of% @LadderGeneral.uniform_guarded_filler :=
  @LadderGeneral.uniform_guarded_filler
theorem shell_refuses_general : type_of% @LadderGeneral.shell_refuses_general :=
  @LadderGeneral.shell_refuses_general
theorem wf_nreplay : type_of% @LadderGeneral.wf_nreplay :=
  @LadderGeneral.wf_nreplay

-- OWE-4923
theorem certNeg_iff_panelEquiv : type_of% @NoOutside.certNeg_iff_panelEquiv :=
  @NoOutside.certNeg_iff_panelEquiv
theorem certC_ceiling : type_of% @NoOutside.certC_ceiling :=
  @NoOutside.certC_ceiling

-- OWE-4925
theorem card4_natural_section : type_of% @PresentationNaturality.card4_natural_section :=
  @PresentationNaturality.card4_natural_section
theorem no_natural_section_of_endo : type_of% @PresentationNaturality.no_natural_section_of_endo :=
  @PresentationNaturality.no_natural_section_of_endo

-- OWE-4926
theorem nonreify_carrier_bound : type_of% @Refusal.nonreify_carrier_bound :=
  @Refusal.nonreify_carrier_bound
theorem reifyUntagged_replay_eq_occurrence : type_of% @Refusal.reifyUntagged_replay_eq_occurrence :=
  @Refusal.reifyUntagged_replay_eq_occurrence
theorem markers_invisible : type_of% @Refusal.markers_invisible :=
  @Refusal.markers_invisible

-- OWE-4927
theorem silent_repetition_inert : type_of% @RefusalFrontier.silent_repetition_inert :=
  @RefusalFrontier.silent_repetition_inert
theorem trace_erasure : type_of% @RefusalFrontier.trace_erasure :=
  @RefusalFrontier.trace_erasure
theorem judgment_carrier_bound : type_of% @RefusalFrontier.judgment_carrier_bound :=
  @RefusalFrontier.judgment_carrier_bound

-- OWE-4928
theorem comp_id : type_of% @RenamingStructure.comp_id :=
  @RenamingStructure.comp_id
theorem id_comp : type_of% @RenamingStructure.id_comp :=
  @RenamingStructure.id_comp
theorem comp_assoc : type_of% @RenamingStructure.comp_assoc :=
  @RenamingStructure.comp_assoc
theorem inv_comp : type_of% @RenamingStructure.inv_comp :=
  @RenamingStructure.inv_comp
theorem comp_inv : type_of% @RenamingStructure.comp_inv :=
  @RenamingStructure.comp_inv
theorem act_id : type_of% @RenamingStructure.act_id :=
  @RenamingStructure.act_id
theorem act_comp : type_of% @RenamingStructure.act_comp :=
  @RenamingStructure.act_comp
theorem act_up_comm_comp : type_of% @RenamingStructure.act_up_comm_comp :=
  @RenamingStructure.act_up_comm_comp

-- OWE-4970
theorem up_iff_legal : type_of% @Attachment.up_iff_legal :=
  @Attachment.up_iff_legal
theorem act_up_comm : type_of% @Attachment.act_up_comm :=
  @Attachment.act_up_comm
theorem path4_star4_not_isomorphic : type_of% @Attachment.path4_star4_not_isomorphic :=
  @Attachment.path4_star4_not_isomorphic
theorem equal_cost_non_isomorphic_extensions : type_of% @Attachment.equal_cost_non_isomorphic_extensions :=
  @Attachment.equal_cost_non_isomorphic_extensions

-- OWE-4970
theorem equal_cost_supplies_no_law : type_of% @RenamingStructure.equal_cost_supplies_no_law :=
  @RenamingStructure.equal_cost_supplies_no_law

-- OWE-4971
theorem const_not_strict : type_of% @ControllerCategory.const_not_strict :=
  @ControllerCategory.const_not_strict
theorem strict_not_unique : type_of% @ControllerCategory.strict_not_unique :=
  @ControllerCategory.strict_not_unique
theorem strict_agree_on_reachable : type_of% @ControllerCategory.strict_agree_on_reachable :=
  @ControllerCategory.strict_agree_on_reachable

-- OWE-4972
theorem allKinds_length : type_of% @ControllerCategory.allKinds_length :=
  @ControllerCategory.allKinds_length
theorem allKinds_complete : type_of% @ControllerCategory.allKinds_complete :=
  @ControllerCategory.allKinds_complete
theorem obst5_certified : type_of% @ControllerCategory.obst5_certified :=
  @ControllerCategory.obst5_certified
theorem live_census : type_of% @ControllerCategory.live_census :=
  @ControllerCategory.live_census
theorem tworule_executable_of_live : type_of% @ControllerCategory.tworule_executable_of_live :=
  @ControllerCategory.tworule_executable_of_live
theorem dead_without_addcol : type_of% @ControllerCategory.dead_without_addcol :=
  @ControllerCategory.dead_without_addcol
theorem dead_without_budget : type_of% @ControllerCategory.dead_without_budget :=
  @ControllerCategory.dead_without_budget
theorem dead_without_refine : type_of% @ControllerCategory.dead_without_refine :=
  @ControllerCategory.dead_without_refine
theorem nonrefuse_agree : type_of% @ControllerCategory.nonrefuse_agree :=
  @ControllerCategory.nonrefuse_agree
theorem refuse_distinguishes : type_of% @ControllerCategory.refuse_distinguishes :=
  @ControllerCategory.refuse_distinguishes

-- OWE-4974
theorem worldAt_quiescent : type_of% @Horizon.worldAt_quiescent :=
  @Horizon.worldAt_quiescent
theorem worldAt_wf : type_of% @Horizon.worldAt_wf :=
  @Horizon.worldAt_wf
theorem budget_saturation_noop : type_of% @Horizon.budget_saturation_noop :=
  @Horizon.budget_saturation_noop
theorem mark_saturation_all_descs : type_of% @Horizon.mark_saturation_all_descs :=
  @Horizon.mark_saturation_all_descs

-- OWE-4975
theorem profile_iff_ray : type_of% @WeightProfile.profile_iff_ray :=
  @WeightProfile.profile_iff_ray
theorem profile_equivalence_positive : type_of% @WeightProfile.profile_equivalence_positive :=
  @WeightProfile.profile_equivalence_positive
theorem profile_support : type_of% @WeightProfile.profile_support :=
  @WeightProfile.profile_support
theorem profile_order : type_of% @WeightProfile.profile_order :=
  @WeightProfile.profile_order
theorem profile_forgets_total : type_of% @WeightProfile.profile_forgets_total :=
  @WeightProfile.profile_forgets_total

-- OWE-4976
theorem signed_square_presentations_split : type_of% @WeightProfile.signed_square_presentations_split :=
  @WeightProfile.signed_square_presentations_split
theorem claimedReadOutUniqueness_false : type_of% @WeightProfile.claimedReadOutUniqueness_false :=
  @WeightProfile.claimedReadOutUniqueness_false
theorem descent_iff_subsingleton_support : type_of% @WeightProfile.descent_iff_subsingleton_support :=
  @WeightProfile.descent_iff_subsingleton_support
theorem unsigned_decoration_determined : type_of% @WeightProfile.unsigned_decoration_determined :=
  @WeightProfile.unsigned_decoration_determined

-- OWE-4926. Lift the one-event invariant to an arbitrary finite history.
open Refusal in
theorem nonreifying_history_bound {m : Mode} {t : Nat}
    (hm : m = .silent ∨ m = .metaMarker ∨ m = .fact) (h : List REvent)
    (ha : ∀ e ∈ h, ∀ tok, e = REvent.admitTok tok → tok = t)
    (s : RState) (hs : AtMostTokR t s) : AtMostTokR t (h.foldl (stepR m) s) := by
  induction h generalizing s with
  | nil => exact hs
  | cons e rest ih =>
    apply ih (fun f hf => ha f (List.mem_cons_of_mem _ hf))
    exact Refusal.nonreify_carrier_bound hm hs (ha e (List.mem_cons_self))

-- OWE-4934. Keep the four entries and the stopping position from the source.
private def costs (i : Fin 4) : Nat := #[4, 3, 5, 1][i.val]
private def repairs (i : Fin 4) : Bool := i == 3

theorem unchecked_tail :
    (∀ i : Fin 4, i.val < 3 → repairs i = false) ∧ repairs 3 = true ∧
    min (costs 0) (min (costs 1) (costs 2)) = 3 ∧ costs 3 = 1 ∧
    (∀ i : Fin 4, i.val < 3 → costs 3 < costs i) := by decide

open ControllerCategory PrimitivePassage

-- OWE-4971. The first admitted occurrence already excludes every constant
-- between the two named controllers, including a constant with a live value.
theorem reachable_step_excludes_constants
    (u : StrictSim fullCtrl noRefCtrl) (t : PState) : u.toSim.f ≠ fun _ => t := by
  intro h
  have gen := u.gen
  have step := u.toSim.comm genesisP (.admitOcc 0)
  rw [h] at gen step
  change t = genesisP at gen
  change t = interpK noRefCtrl.d t (.admitOcc 0) at step
  rw [gen] at step
  exact (by decide : genesisP ≠ interpK noRefCtrl.d genesisP (.admitOcc 0)) step

-- OWE-4972. Test both response routes with the other seven flags arbitrary.
theorem live_iff_both_repairs (d : KindDesc) :
    ResponseLive d ↔
      obstP (replayK d [.setBudget 1, .addCol [0]] OBST0) 0 1 = false ∧
      obstP (replayK d [.refineCol [] 0] LOBST) 0 1 = false := by
  let supports (r a b : Bool) : Prop :=
    let k := { fullK with kRefineCol := r, kAddCol := a, kSetBudget := b }
    (ResponseLiveB k = true) ↔
      obstP (replayK k [.setBudget 1, .addCol [0]] OBST0) 0 1 = false ∧
      obstP (replayK k [.refineCol [] 0] LOBST) 0 1 = false
  have exhaustive : ∀ r a b, supports r a b := by
    intro r a b
    cases r <;> cases a <;> cases b <;> unfold supports <;> decide
  exact exhaustive d.kRefineCol d.kAddCol d.kSetBudget

end Reasoning.AgentFour.GenesisResults
