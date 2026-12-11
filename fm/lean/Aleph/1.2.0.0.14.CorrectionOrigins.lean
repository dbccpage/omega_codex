import Aleph.«1.2.0.0.48.TwoSidedCorrection»

/-!
# Aleph.«1.2.0.0.14.CorrectionOrigins»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/CorrectionOrigins.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.14.CorrectionOrigins` is a filing address.
-/


/-! Changing the named occupants, the occasion, or the source of the returning force
can leave both participants’ complete records fixed. -/

set_option autoImplicit false

open OmegaCodex.Cosmos.TwoSidedCorrection
open OmegaCodex.Cosmos.EncounterPerformance

namespace OmegaCodex.Cosmos.CorrectionOrigins

inductive Name where | a | b
inductive Occasion where | target | earlier

structure Realization where
  record : Session
  leftName : Name
  rightName : Name
  leftOccasion : Occasion
  rightOccasion : Occasion

def actual (x : Realization) : Prop :=
  bothAnswered x.record ∧ x.leftName = .a ∧ x.rightName = .b ∧
    x.leftOccasion = .target ∧ x.rightOccasion = .target

def pooled (x : Realization) := (leftView x.record, rightView x.record)
def aligned (l r : Bool) : Realization := ⟨(live l r).val, .a, .b, .target, .target⟩
def spliced (l r : Bool) := { (aligned l r) with rightOccasion := .earlier }
def exchanged (l r : Bool) := { (aligned l r) with leftName := .b, rightName := .a }

theorem spliced_attack (l r : Bool) :
    actual (aligned l r) ∧ pooled (spliced l r) = pooled (aligned l r) ∧
      bothAnswered (spliced l r).record ∧ ¬ actual (spliced l r) :=
  ⟨⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩, rfl, ⟨rfl,rfl,rfl,rfl⟩,
    fun yes => Occasion.noConfusion yes.2.2.2.2⟩

theorem exchanged_attack (l r : Bool) :
    pooled (exchanged l r) = pooled (aligned l r) ∧
    bothAnswered (exchanged l r).record ∧ ¬ actual (exchanged l r) :=
  ⟨rfl, ⟨rfl,rfl,rfl,rfl⟩, fun yes => Name.noConfusion yes.2.1⟩

theorem pooled_cannot_identify (l r : Bool) :
    ¬ WarrantsAt pooled actual (aligned l r) :=
  fun w => (spliced_attack l r).2.2.2 ((warrantsAt_iff _ _ _).mp w (spliced l r) rfl)

-- Independent motion and force sources. Both humans move in both cases.
structure Mechanics where
  ports : Session
  leftMoved : Bool
  rightMoved : Bool

def records (m : Mechanics) : View × View :=
  ({ (leftView m.ports) with moved := m.leftMoved },
   { (rightView m.ports) with moved := m.rightMoved })

def causalClaim (m : Mechanics) : Prop :=
  m.leftMoved = true ∧ m.rightMoved = true ∧ bothAnswered m.ports

def manual (l r : Bool) : Mechanics := ⟨(live l r).val,true,true⟩
def servoForce (l r : Bool) : Mechanics := ⟨atPair l r .person .standIn,true,true⟩

theorem honest_motion_with_servo (l r : Bool) :
    causalClaim (manual l r) ∧
    (servoForce l r).leftMoved = true ∧ (servoForce l r).rightMoved = true ∧
    records (manual l r) = records (servoForce l r) ∧
    readsLeft (records (servoForce l r)).1 ∧ readsRight (records (servoForce l r)).2 ∧
    ¬ causalClaim (servoForce l r) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
    (both_fixed_readers l r).1.1, (both_fixed_readers l r).2.1, ?_⟩
  intro h
  have impossible : Driver.standIn = .person := h.2.2.2.2.2
  cases impossible

theorem pooling_motion_cannot_identify_cause (l r : Bool) :
    ¬ WarrantsAt records causalClaim (manual l r) :=
  fun w => (honest_motion_with_servo l r).2.2.2.2.2.2
    ((warrantsAt_iff _ _ _).mp w (servoForce l r) rfl)

end OmegaCodex.Cosmos.CorrectionOrigins
