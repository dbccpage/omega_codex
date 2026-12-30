import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.PlaceMatching
import Gln.AnabelianGeometry.Foundations.Curves.PRankTower.ConstantField

namespace PadicSections
namespace G

open PadicSections.B

theorem place_mem_iff_iff_eq {k F : Type} [Field k] [Field F] [Algebra k F] (P Q : HPlace k F) :
    (∀ f : F, f ∈ P.1 ↔ f ∈ Q.1) ↔ P = Q := by
  constructor
  · intro h
    apply Subtype.ext
    ext f
    exact h f
  · rintro rfl f
    exact Iff.rfl

theorem placesOverCorrespond_holds : PlacesOverCorrespond := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ al z z' be hT hH hA H S hO hOS bH hc hle hle'
    be₁ hc₁ V W
  obtain ⟨-, -, -, -, hF₁, hF₂, -⟩ := id hH
  have hk := tIsConst_towerFieldConstants hT H
  let _ : Algebra (FixedFieldInfDelta H) (FixedFieldInfDelta S) := (IntermediateField.inclusion hle).toAlgebra
  let _ : Algebra (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta S) :=
    ((algebraMap (FixedFieldInfDelta H) (FixedFieldInfDelta S)).comp (algebraMap (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H))).toAlgebra
  let _ : Algebra (FixedFieldInfDelta (partner al H)) (FixedFieldInfDelta (partner al S)) :=
    (IntermediateField.inclusion hle').toAlgebra
  let _ : Algebra (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al S)) :=
    ((algebraMap (FixedFieldInfDelta (partner al H)) (FixedFieldInfDelta (partner al S))).comp
      (algebraMap (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)))).toAlgebra
  have hkS : TIsConst S (towerFieldConstants (FixedFieldInfDelta H)) :=
    isConstantField_transfer_fixedField _ (algebraMap (FixedFieldInfDelta H) (FixedFieldInfDelta S)) (fun _ => rfl) (fun _ => rfl) hk
  obtain ⟨Vm, hVm, rfl⟩ := placeUnderValuationSubring_surj hT hF₂ S hOS _ hkS W
  obtain ⟨W₂, h21, h22⟩ := hc Vm hVm
  obtain ⟨W₁, h11, h12⟩ := hc₁ Vm hVm
  have hW₁ : W₁ = placeUnderValuationSubring hT hF₂ S hOS _ hkS Vm hVm := by
    rw [← place_mem_iff_iff_eq]
    intro x
    exact (h11 x).symm
  subst hW₁
  have e1 : PlaceLiesOver₂ (placeUnderValuationSubring hT hF₂ S hOS _ hkS Vm hVm) V ↔ V = W₂ := by
    rw [← place_mem_iff_iff_eq]
    exact forall_congr' fun f => iff_congr Iff.rfl (h21 f)
  have e2 : PlaceLiesOver₂ (be₁ (placeUnderValuationSubring hT hF₂ S hOS _ hkS Vm hVm)) (bH V) ↔ bH V = bH W₂ := by
    rw [← place_mem_iff_iff_eq]
    exact forall_congr' fun f => iff_congr Iff.rfl ((h12 (algebraMap (FixedFieldInfDelta (partner al H)) (FixedFieldInfDelta (partner al S)) f)).symm.trans (h22 f))
  rw [e1, e2, bH.apply_eq_iff_eq]

end G
end PadicSections
