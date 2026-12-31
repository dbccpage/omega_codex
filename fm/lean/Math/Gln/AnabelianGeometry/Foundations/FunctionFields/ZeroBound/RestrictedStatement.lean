import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.NonSpecialPlaces

noncomputable section

namespace PadicSections
namespace H

open B

def ZeroCountLeDegreeOnZeros : Prop :=
  ∀ (E FE : Type) [Field E] [Field FE] [Algebra E FE], IsFunField E FE →
    ∀ z : FE, Transcendental E z → ∀ D : HDiv E FE, 0 ≤ D →
      (∀ (V : HPlace E FE) (t : FE), IsUnif V t → 0 < D V → V.1.valuation z ≤ V.1.valuation t ^ D V) →
      D.deg ≤ (Module.finrank (IntermediateField.adjoin E ({z} : Set FE)) FE : ℤ)

end H
end PadicSections
