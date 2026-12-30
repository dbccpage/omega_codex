import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.IntegralVariable

noncomputable section

namespace PadicSections
namespace H

open B Polynomial

def AllPlacesDiscrete (K F : Type) [Field K] [Field F] [Algebra K F] : Prop :=
  ∀ W : HPlace K F, ∃ t : F, IsUnif W t ∧
    ∀ g : F, g ≠ 0 → ∃ n : ℤ, W.1.valuation g = W.1.valuation t ^ n

def PlaceSeparation : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], AllPlacesDiscrete K F →
    ∀ (S : Finset (HPlace K F)) (V : HPlace K F), ∃ u : F, V.1.valuation u < 1 ∧
      ∀ W ∈ S, W ≠ V → 1 < W.1.valuation u

def PlaceWeakApproximation : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], AllPlacesDiscrete K F →
    ∀ (S : Finset (HPlace K F)) (V : HPlace K F) (ι : Type) [Fintype ι] (y : ι → F) (N : ℕ),
      ∃ h : F, V.1.valuation (h - 1) < 1 ∧ ∀ W ∈ S, W ≠ V → ∀ i : ι, ∀ t : F, IsUnif W t →
        W.1.valuation (h * y i) ≤ W.1.valuation t ^ N

def ResidueBasisLifts : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (V : HPlace K F), 1 ≤ V.deg →
    ∃ c : Fin V.deg → F, (∀ l, c l ∈ V.1) ∧ ∀ g : Fin V.deg → K,
      V.1.valuation (∑ l, algebraMap K F (g l) * c l) < 1 → g = 0

def IndependentModIrreducibleCount : Prop :=
  ∀ (E FE : Type) [Field E] [Field FE] [Algebra E FE] [Algebra (RatFunc E) FE]
    [IsScalarTower E (RatFunc E) FE] [FiniteDimensional (RatFunc E) FE] (J : Type) [Fintype J]
    (p : E[X]), Irreducible p → ∀ b : J → FE,
      (∀ q : J → E[X], ∑ j, PolynomialToFunField (q j) * b j = 0 → ∀ j, p ∣ q j) →
        Fintype.card J ≤ Module.finrank (RatFunc E) FE

def VariableZerosSumBound : Prop :=
  ∀ (E FE : Type) [Field E] [Field FE] [Algebra E FE] [Algebra (RatFunc E) FE]
    [IsScalarTower E (RatFunc E) FE] [FiniteDimensional (RatFunc E) FE]
    (S : Finset (HPlace E FE)) (m : HPlace E FE → ℕ),
      (∀ V ∈ S, ∀ t : FE, IsUnif V t →
        V.1.valuation (algebraMap (RatFunc E) FE RatFunc.X) ≤ V.1.valuation t ^ m V) →
      ∑ V ∈ S, m V * V.deg ≤ Module.finrank (RatFunc E) FE

end H
end PadicSections
