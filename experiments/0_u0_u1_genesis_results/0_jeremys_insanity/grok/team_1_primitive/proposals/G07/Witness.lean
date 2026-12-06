set_option autoImplicit false

namespace GrokCosmos

/-- Pair actually used: `(false, false)` and `(false, true)`.
They collide on `Prod.fst`, not on `Prod.snd`. -/
def leftInput : Bool × Bool := (false, false)
def rightInput : Bool × Bool := (false, true)

/-- The transcript stores only that first bit. -/
def transcript (input : Bool × Bool) : Bool := Prod.fst input

theorem fst_collision : Prod.fst leftInput = Prod.fst rightInput := rfl

theorem not_snd_collision : Prod.snd leftInput ≠ Prod.snd rightInput := by
  decide

theorem inputs_differ : leftInput ≠ rightInput := by
  intro eq
  exact not_snd_collision (congrArg Prod.snd eq)

/-- One stored bit cannot be sent back to both inputs. -/
theorem transcript_cannot_record_both (record : Bool → Bool × Bool) :
    ¬ (record (transcript leftInput) = leftInput ∧
        record (transcript rightInput) = rightInput) :=
  fun both =>
    inputs_differ
      ((both.1.symm.trans (congrArg record fst_collision)).trans both.2)

end GrokCosmos
