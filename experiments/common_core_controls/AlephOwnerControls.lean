/-
Import-based regression controls exercising canonical Aleph owners.
Requires the fm/lean Aleph closure on LEAN_PATH (repository-integrated
build); NOT part of the standalone reference-model runner. No shadow
definitions: every statement below is about the owner's declarations.
-/
import Aleph.Discovery.FiberDescent
import Aleph.«0.8.2.3.0.TaskBoundReplay»

namespace Pr1513OwnerControls

open Aleph.Discovery.FiberDescent
open Aleph.Obstruction
open InstitutionalReasoning

/-- Obstruction owner: checker fires on constant report / identity demand,
clean on identity report (owner's own controls, re-exercised). -/
theorem owner_obstruction_fires :
    obstructionIn (fun _ : Bool => ()) id [false, true] = true :=
  obstructionIn_stop_bit

theorem owner_obstruction_clean :
    obstructionIn (id : Bool → Bool) id [false, true] = false :=
  obstructionIn_identity_clean

/-- Realized/total decoding owner: fiber constancy gives a total decoder
under Nonempty demand; the empty-demand boundary is the owner's theorem. -/
theorem owner_decoder_of_fiber_const {pi : Bool → Bool} {need : Bool → Bool}
    (h : FiberConstant pi need) :
    Factors pi need :=
  factors_of_fiberConstant h

theorem owner_empty_demand_boundary :
    FiberConstant (fun _ : Empty => ())
        (fun e : Empty => (Empty.elim e : Empty))
      ∧ ¬ Factors (fun _ : Empty => ())
        (fun e : Empty => (Empty.elim e : Empty)) :=
  fiberConstant_not_factors_empty_demand

/-- Refinement owner: joint report refines each component. -/
theorem owner_joint_refines {X R S : Type} (p : X → R) (q : X → S) :
    Refines (Aleph.Refinement.Joint p q) p ∧ Refines (Aleph.Refinement.Joint p q) q :=
  ⟨joint_refines_left p q, joint_refines_right p q⟩

/-- Certificate replay + budget refusal owner (TaskBoundReplay tied
example): genuine receipt checks as repaired with positive paid cost. -/
theorem owner_replay_receipt :
    Aleph.TaskBoundReplay.check Aleph.TaskBoundReplay.TiedExample.task
        Aleph.TaskBoundReplay.TiedExample.receipt .repaired = true :=
  Aleph.TaskBoundReplay.TiedExample.accepted_and_paid.1

theorem owner_budget_refusal_checked {n m : Nat}
    {t : Aleph.PricedFeatures.Access n m}
    {r : Aleph.TaskBoundReplay.Record n m}
    (ok : Aleph.TaskBoundReplay.check t r .budgetRefused = true) :
    ∀ mask < 2^m, Aleph.PricedFeatures.check t
      (Aleph.PricedFeatures.identifiers m mask) = false :=
  Aleph.TaskBoundReplay.checked_budget_refusal ok

end Pr1513OwnerControls

#print axioms Pr1513OwnerControls.owner_obstruction_fires
#print axioms Pr1513OwnerControls.owner_decoder_of_fiber_const
#print axioms Pr1513OwnerControls.owner_joint_refines
#print axioms Pr1513OwnerControls.owner_replay_receipt
#print axioms Pr1513OwnerControls.owner_budget_refusal_checked
