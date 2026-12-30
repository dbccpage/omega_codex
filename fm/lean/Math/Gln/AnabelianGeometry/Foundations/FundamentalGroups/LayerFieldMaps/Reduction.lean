import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Reduction
import Gln.AnabelianGeometry.Foundations.Assembly.FieldMap.Main

noncomputable section

namespace PadicSections
namespace G

open B

section NormalLayerFieldMaps

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

def LayerPlaceBijectionDataAt (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l)
    (H : Subgroup (fullTowerGaloisGroup k L A l)) : Prop :=
  ∃ bH : layerPlace H ≃ layerPlace (partnerSubgroup₂ al H), FieldMapData l bH ∧
    ∀ W : fullTowerPlace k L A l, ∃ V : layerPlace H, liesOverLayerPlace H W V ∧ liesOverLayerPlace (partnerSubgroup₂ al H) (be W) (bH V)

def LayerMapsKeepPlaces (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l)
    (th : ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) → H.Normal →
      fixedLayer H →+* maximalProLExtension k' L' A' l) : Prop :=
  (∀ (H : Subgroup (fullTowerGaloisGroup k L A l)) hH hN (x : fixedLayer H), th H hH hN x ∈ fixedLayer (partnerSubgroup₂ al H)) ∧
  (∀ H hH hN, ∀ y ∈ fixedLayer (partnerSubgroup₂ al H), ∃ x : fixedLayer H, th H hH hN x = y) ∧
  (∀ (H : Subgroup (fullTowerGaloisGroup k L A l)) hH hN (W : fullTowerPlace k L A l) (x : fixedLayer H), (x : maximalProLExtension k L A l) ∈ W.1 ↔ th H hH hN x ∈ (be W).1)

end NormalLayerFieldMaps

structure LayerFieldMapHypotheses : Prop where
  inst : ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l), towerPairHypotheses p l k L A k' L' A' al →
    TowerKummerRelationProps al z z' → matchesPlacesByInertia al be → TowerPlaceMatchingProps al z z' be → KeepsPrincipalDivisorsOnLayers al be →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) → H.Normal → LayerPlaceBijectionDataAt al be H
  equiv : ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l)
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l) th, towerPairHypotheses p l k L A k' L' A' al → matchesPlacesByInertia al be →
    LayerMapsKeepPlaces al be th → ∀ (g : fullTowerGaloisGroup k L A l) (H : Subgroup (fullTowerGaloisGroup k L A l)) hH hN (x y : fixedLayer H),
      (y : maximalProLExtension k L A l) = g (x : maximalProLExtension k L A l) → al g (th H hH hN x) = th H hH hN y
  tower : ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l)
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l) th, towerPairHypotheses p l k L A k' L' A' al → matchesPlacesByInertia al be →
    LayerMapsKeepPlaces al be th →
    (∀ (g : fullTowerGaloisGroup k L A l) (H : Subgroup (fullTowerGaloisGroup k L A l)) hH hN (x y : fixedLayer H),
      (y : maximalProLExtension k L A l) = g (x : maximalProLExtension k L A l) → al g (th H hH hN x) = th H hH hN y) →
    ∀ (H₁ H₂ : Subgroup (fullTowerGaloisGroup k L A l)) h₁ h₂ n₁ n₂, H₁ ≤ H₂ → ∀ (x : fixedLayer H₂) (y : fixedLayer H₁),
      (x : maximalProLExtension k L A l) = y → th H₁ h₁ n₁ y = th H₂ h₂ n₂ x

theorem exists_layerFieldMap_matching_places {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l)
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (hI : LayerPlaceBijectionDataAt al be H) :
    ∃ φ : fixedLayer H →+* maximalProLExtension k' L' A' l, (∀ x, φ x ∈ fixedLayer (partnerSubgroup₂ al H)) ∧
      (∀ y ∈ fixedLayer (partnerSubgroup₂ al H), ∃ x, φ x = y) ∧
      ∀ (W : fullTowerPlace k L A l) (x : fixedLayer H), (x : maximalProLExtension k L A l) ∈ W.1 ↔ φ x ∈ (be W).1 := by
  obtain ⟨bH, hIn, hW⟩ := hI
  obtain ⟨e, he, -⟩ := ringIsoInducesPlaceMap_of_fieldMapInputs (fieldMapInputs_holds l _ _ _ _) bH hIn
  refine ⟨(fixedLayer (partnerSubgroup₂ al H)).val.toRingHom.comp e.toRingHom, fun x => (e x).2,
    fun y hy => ⟨e.symm ⟨y, hy⟩, by simp⟩, fun W x => ?_⟩
  obtain ⟨V, h1, h2⟩ := hW W
  have a1 : (x : maximalProLExtension k L A l) ∈ W.1 ↔ x ∈ V.1 := by rw [← h1]; rfl
  have a2 : ((e x : fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l) ∈ (be W).1 ↔ e x ∈ (bH V).1 := by
    rw [← h2]; rfl
  rw [a1, he V x]
  exact a2.symm

theorem layerFieldMapsExist_of_hypotheses (Lv : LayerFieldMapHypotheses) : LayerFieldMapsExist := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hH hK hb hA hL
  have hlev : ∀ (H : Subgroup (fullTowerGaloisGroup k L A l)), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) → H.Normal →
      ∃ φ : fixedLayer H →+* maximalProLExtension k' L' A' l, (∀ x, φ x ∈ fixedLayer (partnerSubgroup₂ al H)) ∧
        (∀ y ∈ fixedLayer (partnerSubgroup₂ al H), ∃ x, φ x = y) ∧
        ∀ (W : fullTowerPlace k L A l) (x : fixedLayer H), (x : maximalProLExtension k L A l) ∈ W.1 ↔ φ x ∈ (be W).1 :=
    fun H hO hN => exists_layerFieldMap_matching_places al be H (Lv.inst p l k L A k' L' A' al z z' be hH hK hb hA hL H hO hN)
  choose th h1 h2 h3 using hlev
  have hP : LayerMapsKeepPlaces al be th := ⟨h1, h2, h3⟩
  have hE := Lv.equiv p l k L A k' L' A' al be th hH hb hP
  refine ⟨th, h1, h2, h3, ?_, ?_⟩
  · intro H₁ H₂ a₁ a₂ n₁ n₂ hle x y hxy
    refine ⟨1, ?_⟩
    rw [show proLTowerConstant k' L' A' l 1 = 1 by simp [proLTowerConstant], one_mul]
    exact Lv.tower p l k L A k' L' A' al be th hH hb hP hE H₁ H₂ a₁ a₂ n₁ n₂ hle x y hxy
  · intro g H a n x y hxy
    refine ⟨1, ?_⟩
    rw [show proLTowerConstant k' L' A' l 1 = 1 by simp [proLTowerConstant], one_mul]
    exact hE g H a n x y hxy

end G
end PadicSections

end
