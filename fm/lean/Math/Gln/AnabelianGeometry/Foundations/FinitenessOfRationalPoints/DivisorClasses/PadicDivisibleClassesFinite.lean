import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TorsionWeilPairing

namespace PadicSections
namespace B

def KummerPicZeroDivisibleFiniteOfPoint : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E F : Type) [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    [Field F] [Algebra E F], IsFunField E F → (∃ V : HPlace E F, V.deg = 1) →
    (⋂ a : ℕ, Set.range fun y : PicardZero E F => (p ^ a) • y).Finite

theorem kummer_picZeroDivisibleFiniteOfPoint_of_finite (h : KummerPicZeroDivisibleClassesFinite) : KummerPicZeroDivisibleFiniteOfPoint :=
  fun p _ E F _ _ _ _ _ hF _ => h p E F hF

end B
end PadicSections
