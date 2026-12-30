import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.TowerFields
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.MapOfPlaces
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.ConstantField
import Gln.AnabelianGeometry.Foundations.Curves.ConstantField.PlaceEquivalence

noncomputable section

namespace PadicSections
namespace G

open B

theorem constantExtensionIsFunctionField₃_holds : ConstantExtensionIsFunctionField₃ := by
  intro p l ka K _ _ _ _ _ hl hlk hF H hH
  have hk := tLeaves.kk ka K l H _ (tIsConst_towerFieldConstants tLeaves H)
  refine ⟨hk.1, tLeaves.fn ka K l hF H hH _ (tIsConst_towerFieldConstants tLeaves H), ?_⟩
  intro h0
  apply hlk
  rw [ringChar.spec] at h0 ⊢
  rw [← hk.2.2.1]
  exact h0

theorem placeRestrictionSurjective₂_holds : PlaceRestrictionSurjective₂ := by
  intro p l ka K _ _ _ _ _ hl hF H hH P
  obtain ⟨V, hV⟩ := (tLeaves.res ka K l hF H hH).2 P.1
  exact ⟨V, hV.symm⟩

theorem principalDivisorsOnPlaces_holds : PrincipalDivisorsOnPlaces := by
  intro p l ka K _ _ _ _ _ hl hF H hH D
  have hG := tGen_fix tLeaves hF H hH (towerFieldConstants (FixedFieldInfDelta H)) (tIsConst_towerFieldConstants tLeaves H)
  constructor
  · intro hD
    obtain ⟨E, hE⟩ := hG.surj D hD.1
    refine ⟨hD.1, ?_⟩
    rw [← hE, divisorOnConstantPlaces_tDiv, ← hG.isPrincipalIff, hE]
    exact hD
  · rintro ⟨h0, hp⟩
    obtain ⟨E, hE⟩ := hG.surj D h0
    rw [← hE, divisorOnConstantPlaces_tDiv] at hp
    rw [← hE]
    exact (hG.isPrincipalIff E).2 hp

theorem inducedPlaceBijection₂_of (hop : PartnerSubgroupIsOpen) : InducedPlaceBijection₂ := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ al z z' be hH hA H hHo
  exact tBetaLeaf_holds l ka₁ ka₂ K₁ K₂ al z z' be hH hA H hHo (hop l ka₁ ka₂ K₁ K₂ al H hHo) _ _
    (tIsConst_towerFieldConstants tLeaves H) (tIsConst_towerFieldConstants tLeaves (partner al H))

end G
end PadicSections

end
