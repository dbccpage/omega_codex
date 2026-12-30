import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.TowerDivisors
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

theorem towerIsFunctionFieldOverConstants_of_leaves (hT : TLeaves) : TowerIsFunctionFieldOverConstants := by
  intro l ka K _ _ _ _ _ _ hF H hH
  exact ⟨(hT.kk ka K l H _ (tIsConst_towerFieldConstants hT H)).1, hT.fn ka K l hF H hH _ (tIsConst_towerFieldConstants hT H)⟩

theorem constantPlaceRestrictionSurjective_of_leaves (hT : TLeaves) : PlaceOverConstantsRestrictionSurjective := by
  intro l ka K _ _ _ _ _ _ hF H hH P
  obtain ⟨V, hV⟩ := (hT.res ka K l hF H hH).2 P.1
  exact ⟨V, hV.symm⟩

theorem divisorOnConstantPlaces_tDiv {ka K : Type} [Finite ka] [Field K] {l : ℕ} (E : IntermediateField K (M ka K l))
    (X : HDiv (towerFieldConstants E) E) : DivisorOnPlacesOverConstants E (tDiv (towerFieldConstants E) X) = X := by
  ext P
  show (Finsupp.mapDomain (fun W : HPlace (towerFieldConstants E) E => W.1) X) P.1 = X P
  exact Finsupp.mapDomain_apply_of_injective (fun _ _ h => Subtype.ext h) X P

theorem principalDivisorOnConstantPlaces_of_tower (hT : TLeaves) : PrincipalDivisorOnPlacesOverConstants := by
  intro l ka K _ _ _ _ _ _ hF H hH D
  have hG := tGen_fix hT hF H hH (towerFieldConstants (FixedFieldInfDelta H)) (tIsConst_towerFieldConstants hT H)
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

end G
end PadicSections

end
