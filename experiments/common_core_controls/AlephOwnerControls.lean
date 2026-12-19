/-
Import-based regression controls exercising canonical Aleph owners.
Built directly via `lake build ExperimentsCommonCoreControls` against the
pinned toolchain (`leanprover/lean4:v4.33.0`). No shadow definitions:
every statement below references canonical owner declarations directly.
-/
import Aleph.«0.2.3.1.3.FiberDescent»
import Aleph.«0.2.1.3.2.ImageFactorBridge»
import Aleph.«0.4.3.0.0.PresentationTransport»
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

/-- Image-factor owner: empty source satisfies no obstruction pair and admits
realized/subtype decoders, while no total decoder exists into `Empty`. -/
theorem owner_image_factor_empty_boundary :
    (¬ ∃ a b, O emptyReport emptyAnswer a b) ∧
    ¬ Factors emptyReport emptyAnswer ∧
    (∃ decode : RealizedReportFiber emptyReport → Aleph.EmptyCarrier.Presentation,
      ∀ a, decode (Quotient.mk (ReportKernel emptyReport) a) = emptyAnswer a) ∧
    (∃ d : Aleph.ImageFactor.SubtypeImage emptyReport → Aleph.EmptyCarrier.Presentation,
      ∀ a, d ⟨emptyReport a, ⟨a, rfl⟩⟩ = emptyAnswer a) ∧
    ¬ Nonempty (Unit → Aleph.EmptyCarrier.Presentation) ∧
    ¬ Nonempty (Aleph.ImageFactor.SubtypeImage emptyReport) :=
  Aleph.ImageFactor.empty_source_two_encodings

/-- Presentation-transport owner: XOR obstruction transports along `xorNegPath`. -/
theorem owner_presentation_transport_xor :
    O (Aleph.PresentationTransport.comparison WitnessedDifference.WitnessedIdentityGroupoid.xorPres)
      Prod.fst (true, false) (false, true) ∧
    O (Aleph.PresentationTransport.comparison WitnessedDifference.WitnessedIdentityGroupoid.xorPres)
      (fun pair => (Aleph.PresentationTransport.pullPair
        WitnessedDifference.WitnessedIdentityGroupoid.xorNegPath pair).1)
      (Aleph.PresentationTransport.sendPair
        WitnessedDifference.WitnessedIdentityGroupoid.xorNegPath (true, false))
      (Aleph.PresentationTransport.sendPair
        WitnessedDifference.WitnessedIdentityGroupoid.xorNegPath (false, true)) :=
  Aleph.PresentationTransport.xor_obstruction_moves

/-- Refinement owner: joint report refines each component. -/
theorem owner_joint_refines {X R S : Type} (p : X → R) (q : X → S) :
    Refines (Aleph.Refinement.Joint p q) p ∧ Refines (Aleph.Refinement.Joint p q) q :=
  ⟨joint_refines_left p q, joint_refines_right p q⟩

/-- Fenced positive control ONLY (not substantive repair discovery):
adjoining the demand `p'(x) = (p(x), d(x))` necessarily factors `d` via
`g(r, q) = q`. This checks the trivial projection property, not whether a
useful, compatible, or minimal repair has been found. -/
theorem owner_vacuous_adjoin_positive_control {X R Q : Type} (p : X → R) (d : X → Q) :
    ∃ g : R × Q → Q, ∀ x, g (Aleph.Refinement.Joint p d x) = d x :=
  ⟨Prod.snd, fun _ => rfl⟩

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
#print axioms Pr1513OwnerControls.owner_obstruction_clean
#print axioms Pr1513OwnerControls.owner_decoder_of_fiber_const
#print axioms Pr1513OwnerControls.owner_empty_demand_boundary
#print axioms Pr1513OwnerControls.owner_image_factor_empty_boundary
#print axioms Pr1513OwnerControls.owner_presentation_transport_xor
#print axioms Pr1513OwnerControls.owner_joint_refines
#print axioms Pr1513OwnerControls.owner_vacuous_adjoin_positive_control
#print axioms Pr1513OwnerControls.owner_replay_receipt
#print axioms Pr1513OwnerControls.owner_budget_refusal_checked
