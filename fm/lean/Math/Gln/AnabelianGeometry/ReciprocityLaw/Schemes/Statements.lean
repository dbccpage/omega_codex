import Gln.AnabelianGeometry.ReciprocityLaw.Curves
import Gln.AnabelianGeometry.ReciprocityLaw.FunctionField

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Step

def CurveOverIffModel : Prop :=
  ∀ (K k : Type) [Field K] [CharZero K] [Field k] [Algebra K k] (X : Extension K),
    X.IsCurveOver k ↔ Nonempty (X.Model k)

def CurveIffCurveOver : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (X : Extension K), X.IsCurve ↔ X.IsCurveOver K

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Step
