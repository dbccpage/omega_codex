import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G

open PadicSections.B

def VanishingDegreeCount : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (N n : ℕ) (G₀ : HDiv k F) (Q : Fin N → HPlace k F) (w : HPlace k F) (f : F),
      f ≠ 0 → f ∈ LSp G₀ → HDiv.deg G₀ = (n : ℤ) * N + 1 → (∀ j, G₀ (Q j) = 0) → G₀ w = 0 →
      (∀ i j, i ≠ j → Q i ≠ Q j) → (∀ j, Q j ≠ w) →
      (∀ j (u : F), IsUnif (Q j) u → (Q j).1.valuation f ≤ (Q j).1.valuation u ^ n) →
      w.1.valuation f < 1 →
      IsDivOf k F f ((n : ℤ) • ∑ j, Finsupp.single (Q j) (1 : ℤ) + Finsupp.single w 1 - G₀)

def JetCoefficientsVanish : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (Q : HPlace k F) (u : F), IsUnif Q u → ∀ (n : ℕ) (a : Fin n → k),
      Q.1.valuation (∑ i, algebraMap k F (a i) * u ^ (i : ℕ)) ≤ Q.1.valuation u ^ n → ∀ i, a i = 0

end G
end PadicSections
