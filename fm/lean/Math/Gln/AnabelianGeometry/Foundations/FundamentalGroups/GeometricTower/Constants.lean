import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.OrdinarityOverConstants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.LayerSpecifications

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def towerConstantSubfield {ka K : Type} [Finite ka] [Field K] {l : ℕ}
    (E : IntermediateField (ConstantFieldCompositum₃ ka K) (proL ka K l)) : Subfield E :=
  Subfield.closure {x : E | IsProLTowerConstant (x : proL ka K l)}

variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

def CanonicalDivisorKummerProperty (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) (z : ℕ → proL ka₂ K₂ l)
    (z' : ℕ → proL ka₁ K₁ l) : Prop :=
  ∀ H : Subgroup (proLGeometricGroup ka₂ K₂ l), IsKrullOpenSubgroup H →
    ∀ (f : geometricLevelField H) (f' : geometricLevelField (imageSubgroupUnderIso al H)), GeometricKummerRelation al z z' H 1 f f' →
      ∀ (t : geometricLevelField H) (BB Df : HDiv (towerConstantSubfield (geometricLevelField H)) (geometricLevelField H))
        (t' : geometricLevelField (imageSubgroupUnderIso al H))
        (BB' Df' : HDiv (towerConstantSubfield (geometricLevelField (imageSubgroupUnderIso al H))) (geometricLevelField (imageSubgroupUnderIso al H))),
        FormDivIs (dd (k := towerConstantSubfield (geometricLevelField H)) t) (2 • BB) → IsDivOf _ _ f Df →
        FormDivIs (dd (k := towerConstantSubfield (geometricLevelField (imageSubgroupUnderIso al H))) t') (2 • BB') →
          IsDivOf _ _ f' Df' →
        (∃ V, ¬ (l : ℤ) ∣ Df V) → (Ord l BB Df ↔ Ord l BB' Df')

end G
end PadicSections

end
