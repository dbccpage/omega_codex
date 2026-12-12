/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/EffectAckCrash.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

namespace WitnessedDifference.EffectAckCrash

inductive Cut where
  | beforeEffect | afterEffect
  deriving DecidableEq

inductive Retry where
  | hold | run
  deriving DecidableEq

/-- One serial recovery decision for an effect whose executions accumulate. -/
def total : Cut → Retry → Nat
  | .beforeEffect, .hold => 0
  | .beforeEffect, .run => 1
  | .afterEffect, .hold => 1
  | .afterEffect, .run => 2

/-- The observation includes all the durable evidence supplied to the policy. -/
theorem indistinguishable_cuts_no_exactly_once {Evidence : Type}
    (observe : Cut → Evidence) (retry : Evidence → Retry)
    (sameEvidence : observe .beforeEffect = observe .afterEffect) :
    ¬ (total .beforeEffect (retry (observe .beforeEffect)) = 1 ∧
       total .afterEffect (retry (observe .afterEffect)) = 1) := by
  rw [← sameEvidence]
  cases retry (observe .beforeEffect) <;> decide

/-- Retrying an unrecorded completed effect repeats it in the declared model. -/
theorem retry_after_effect_counts_twice : total .afterEffect .run = 2 := rfl

/-- A supplied, correct per-effect readback resolves the choice. -/
def choiceForKnownCut : Cut → Retry
  | .beforeEffect => .run
  | .afterEffect => .hold

theorem observed_cut_suffices (cut : Cut) : total cut (choiceForKnownCut cut) = 1 := by
  cases cut <;> rfl

end WitnessedDifference.EffectAckCrash
