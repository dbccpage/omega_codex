set_option autoImplicit false

namespace GrokCosmos

def panelA : Bool × Bool := (false, false)
def panelB : Bool × Bool := (false, true)

/-- Coordinate both parties read. -/
def attended (panel : Bool × Bool) : Bool := Prod.fst panel

/-- Coordinate both parties ignore. -/
def bystander (panel : Bool × Bool) : Bool := Prod.snd panel

theorem difference_only_on_bystander :
    attended panelA = attended panelB ∧ bystander panelA ≠ bystander panelB := by
  decide

theorem panels_differ : panelA ≠ panelB := by
  intro eq
  exact difference_only_on_bystander.2 (congrArg bystander eq)

/-- The shared reading does not report the difference on the ignored coordinate. -/
theorem ignored_bystander_blocks :
    (attended panelA != attended panelB) = false := by
  decide

theorem both_parties_miss (party : Bool → Bool) :
    party (attended panelA) = party (attended panelB) :=
  congrArg party difference_only_on_bystander.1

end GrokCosmos
