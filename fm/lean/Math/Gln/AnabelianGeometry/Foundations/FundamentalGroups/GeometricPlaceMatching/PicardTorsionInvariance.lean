import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricPlaceMatching.PicardTorsionCount
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricPlaceMatching.Fibers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.LevelStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

section
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}

theorem mapsOntoLevelConstants_proLLayerConstants (hL : GeometricLevelProperties) (H : Subgroup (proLGeometricGroup ka K l)) :
    MapsOntoLevelConstants H (proLLayerConstants (geometricLevelField H)) := by
  intro x
  have hc := hL.cst ka K l H
  constructor
  · rintro ⟨c, rfl⟩
    have : ((c : geometricLevelField H)) ∈ towerConstantSubfield (geometricLevelField H) := by
      rw [← hc]; exact c.2
    exact (hL.const ka K l H _).1 this
  · intro hx
    have h1 : x ∈ towerConstantSubfield (geometricLevelField H) := (hL.const ka K l H x).2 hx
    rw [← hc] at h1
    exact ⟨⟨x, h1⟩, rfl⟩

theorem picZeroTorsionCard_geometricLevelField (hL : GeometricLevelProperties) (hK : IsFunField ka K) (H : Subgroup (proLGeometricGroup ka K l))
    (hH : IsKrullOpenSubgroup H) (n : ℕ) :
    picZeroTorsionCard (geometricLevelField H) n =
      Nat.card (B.Pic0Tors (proLLayerConstants (IntermediateField.fixedField H)) (IntermediateField.fixedField H) n) := by
  have hI := mapsOntoLevelConstants_proLLayerConstants hL H
  obtain ⟨hac, -, -, hv⟩ := hL.kk ka K l H (proLLayerConstants (geometricLevelField H)) hI
  have hf := hL.fn ka K l hK H hH (proLLayerConstants (geometricLevelField H)) hI
  exact picZeroTorsionCard_eq_card (proLLayerConstants (geometricLevelField H)) hac hf hv n

end

section
variable {ka₁ ka₂ K₁ K₂ : Type} [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
  [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] {l : ℕ}

theorem picZero_torsion_card_eq_image_subgroup (hL : GeometricLevelProperties) (p : ℕ) (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l)
    (hK₁ : IsFunField ka₁ K₁) (hK₂ : IsFunField ka₂ K₂) (hr : proLPreservesGenusTorsion p al)
    (H : Subgroup (proLGeometricGroup ka₂ K₂ l)) (hH : IsKrullOpenSubgroup H) :
    picZeroTorsionCard (geometricLevelField H) l = picZeroTorsionCard (geometricLevelField (imageSubgroupUnderIso al H)) l := by
  rw [picZeroTorsionCard_geometricLevelField hL hK₂ H hH l,
    picZeroTorsionCard_geometricLevelField hL hK₁ (imageSubgroupUnderIso al H) (partner_open al H hH) l]
  exact (hr H hH).2.2

end

end G
end PadicSections

end
