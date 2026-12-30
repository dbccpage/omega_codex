import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.NonSpecialPlaces

noncomputable section

namespace PadicSections
namespace H

open B

def PlacesDiscreteFiniteDegree : Prop :=
  ∀ (E FE : Type) [Field E] [Field FE] [Algebra E FE], IsFunField E FE →
    ∀ V : HPlace E FE, (∃ t : FE, IsUnif V t ∧
      ∀ h : FE, h ≠ 0 → ∃ n : ℤ, V.1.valuation h = V.1.valuation t ^ n) ∧ 1 ≤ V.deg

def ZeroCountLeDegree : Prop :=
  ∀ (E FE : Type) [Field E] [Field FE] [Algebra E FE], IsFunField E FE →
    ∀ z : FE, Transcendental E z → ∀ D : HDiv E FE, 0 ≤ D → InL (-D) z →
      D.deg ≤ (Module.finrank (IntermediateField.adjoin E ({z} : Set FE)) FE : ℤ)

end H
end PadicSections
