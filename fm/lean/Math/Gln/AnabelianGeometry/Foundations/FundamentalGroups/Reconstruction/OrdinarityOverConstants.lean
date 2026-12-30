import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.OrdinaryCovers

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def towerFieldConstants {ka K : Type} [Finite ka] [Field K] {l : ℕ} (E : IntermediateField K (M ka K l)) :
    Subfield E :=
  Subfield.closure {x : E | IsConstM (x : M ka K l)}

variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

def OrdinarityMatchedOnPlaces (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l) :
    Prop :=
  ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
    ∀ (f : FixedFieldInfDelta H) (f' : FixedFieldInfDelta (partner al H)), PrimePowerKummerRelation al z z' (H ⊓ Delta ka₂ K₂ l) 1 f f' →
      ∀ (t : FixedFieldInfDelta H) (BB Df : HDiv (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)) (t' : FixedFieldInfDelta (partner al H))
        (BB' Df' : HDiv (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H))),
        FormDivIs (dd (k := towerFieldConstants (FixedFieldInfDelta H)) t) (2 • BB) → IsDivOf _ _ f Df →
        FormDivIs (dd (k := towerFieldConstants (FixedFieldInfDelta (partner al H))) t') (2 • BB') → IsDivOf _ _ f' Df' →
        (∃ V, ¬ (l : ℤ) ∣ Df V) → (Ord l BB Df ↔ Ord l BB' Df')

end G
end PadicSections

end
