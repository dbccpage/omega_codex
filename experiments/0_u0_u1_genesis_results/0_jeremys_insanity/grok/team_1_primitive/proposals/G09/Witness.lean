set_option autoImplicit false

namespace GrokCosmos

def before : Bool × Bool := (false, false)
def after : Bool × Bool := (false, true)

def fstComparison (p q : Bool × Bool) : Bool := Prod.fst p != Prod.fst q

def sndComparison (p q : Bool × Bool) : Bool := Prod.snd p != Prod.snd q

/-- Switching the right factor changes `Prod.snd` and leaves `Prod.fst` unchanged. -/
theorem right_factor_switch :
    fstComparison before after = false ∧ sndComparison before after = true := by
  decide

end GrokCosmos
