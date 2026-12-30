import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfUnitDivisors.FromSinglePole

noncomputable section

namespace PadicSections
namespace K

open B V

def RUnitS_Pole : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (V₀ : HPlace E F) (hV₀ : V₀.deg = 1) (ψ : F) (m : ℕ), ψ ∈ G.A →
    (∀ V : HPlace E F, V ≠ V₀ → ψ ∈ V.1) → InL (Finsupp.single V₀ (m : ℤ)) ψ →
    InL (Finsupp.single (G.redPt2 h V₀ hV₀) (m : ℤ)) (G.red ψ)

def RUnitS_Exist : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (V : HPlace E F) (hV : V.deg = 1) (m : ℕ), 2 * G.genus ≤ (m : ℤ) →
    ∃ χ : F, χ ∈ G.A ∧ (∀ V' : HPlace E F, V' ≠ V → χ ∈ V'.1) ∧
      InL (Finsupp.single V (m : ℤ)) χ ∧
      ∀ t : Fb, IsUnif (G.redPt2 h V hV) t →
        (G.redPt2 h V hV).1.valuation (G.red χ) = (G.redPt2 h V hV).1.valuation t ^ (-(m : ℤ))

end K
end PadicSections
