import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelationConjugation
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms

noncomputable section

namespace PadicSections
namespace G

section Forms
variable {F : Type} [Field F]

def IsDivisorOf (f : F) (D : ValuationDivisor₂ F) : Prop :=
  D ⊤ = 0 ∧ ∀ V : ValuationSubring F, V ≠ ⊤ → HasOrderAtValuationSubring V f (D V)

def IsDivisorOfForm (ω : KaehlerDifferential ℤ F) (Z : ValuationDivisor₂ F) : Prop :=
  Z ⊤ = 0 ∧ ∀ V : ValuationSubring F, V ≠ ⊤ → ∃ u h : F,
    (V.valuation u < 1 ∧ ∀ a : F, V.valuation a < 1 → V.valuation a ≤ V.valuation u) ∧
    ω = h • KaehlerDifferential.D ℤ F u ∧ HasOrderAtValuationSubring V h (Z V)

def RiemannRochSpaceTrivial (D : ValuationDivisor₂ F) : Prop :=
  ∀ f : F, f ≠ 0 → ∃ V : ValuationSubring F, V ≠ ⊤ ∧ ∃ m : ℤ, HasOrderAtValuationSubring V f m ∧ m + D V < 0

def rhDivisor (l : ℕ) (D : ValuationDivisor₂ F) : ValuationDivisor₂ F := D.mapRange (rhZ l) (rhZ_zero l)

def IsOrdinaryKummerCover (l : ℕ) (BB Df : ValuationDivisor₂ F) : Prop :=
  ∀ j : ℤ, ¬ (l : ℤ) ∣ j → RiemannRochSpaceTrivial (BB + rhDivisor l (j • Df))

end Forms

variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

def OrdinarityMatched (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l) :
    Prop :=
  ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
    ∀ (f : FixedFieldInfDelta H) (f' : FixedFieldInfDelta (partner al H)), PrimePowerKummerRelation al z z' (H ⊓ Delta ka₂ K₂ l) 1 f f' →
      (¬ ∃ c : FixedFieldInfDelta H, c ^ l = f) →
      ∀ (t : FixedFieldInfDelta H) (BB Df : ValuationDivisor₂ (FixedFieldInfDelta H)) (t' : FixedFieldInfDelta (partner al H))
        (BB' Df' : ValuationDivisor₂ (FixedFieldInfDelta (partner al H))),
        IsDivisorOfForm (KaehlerDifferential.D ℤ _ t) (2 • BB) → IsDivisorOf f Df →
        IsDivisorOfForm (KaehlerDifferential.D ℤ _ t') (2 • BB') → IsDivisorOf f' Df' →
        (IsOrdinaryKummerCover l BB Df ↔ IsOrdinaryKummerCover l BB' Df')

end G
end PadicSections

end
