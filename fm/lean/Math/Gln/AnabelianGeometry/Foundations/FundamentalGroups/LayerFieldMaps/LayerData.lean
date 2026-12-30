import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.Reduction

noncomputable section

namespace PadicSections
namespace G

open B

def LayerPlaceBijection : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l), towerPairHypotheses p l k L A k' L' A' al → matchesPlacesByInertia al be →
    TowerPlaceMatchingProps al z z' be → ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      ∃ bH : layerPlace H ≃ layerPlace (partnerSubgroup₂ al H),
        ∀ W : fullTowerPlace k L A l, ∃ V : layerPlace H, liesOverLayerPlace H W V ∧ liesOverLayerPlace (partnerSubgroup₂ al H) (be W) (bH V)

def LayerConstantsFunField : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      ringChar (fullTowerLayerConstants (fixedLayer H)) = p ∧ ((l : fullTowerLayerConstants (fixedLayer H)) ≠ 0) ∧ IsAlgClosed (fullTowerLayerConstants (fixedLayer H)) ∧
        IsFunField (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H)

def PlaceBijectionKeepsPrincipal : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l),
    towerPairHypotheses p l k L A k' L' A' al → KeepsPrincipalDivisorsOnLayers al be →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ bH : layerPlace H ≃ layerPlace (partnerSubgroup₂ al H),
      (∀ W : fullTowerPlace k L A l, ∃ V : layerPlace H, liesOverLayerPlace H W V ∧ liesOverLayerPlace (partnerSubgroup₂ al H) (be W) (bH V)) →
      ∀ D : HDiv (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H), D ∈ Prin (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) ↔
        DivisorPushforward bH D ∈ Prin (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H))

def LayerKummerCovers : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l), towerPairHypotheses p l k L A k' L' A' al →
    TowerKummerRelationProps al z z' → matchesPlacesByInertia al be → TowerPlaceMatchingProps al z z' be → KeepsPrincipalDivisorsOnLayers al be →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) → H.Normal →
    ∀ bH : layerPlace H ≃ layerPlace (partnerSubgroup₂ al H),
      (∀ W : fullTowerPlace k L A l, ∃ V : layerPlace H, liesOverLayerPlace H W V ∧ liesOverLayerPlace (partnerSubgroup₂ al H) (be W) (bH V)) →
      ∀ (h : fixedLayer H) (E : HDiv (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H)), IsNonconstantFunction (fullTowerLayerConstants (fixedLayer H)) h →
        IsDivOf (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) h E → IsReducedDivisor E → E ≠ 0 →
        ∀ h' : fixedLayer (partnerSubgroup₂ al H),
          IsDivOf (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H)) h' (DivisorPushforward bH E) →
          KummerCoversMatch l bH h h'

theorem partnerSubgroup_isOpen {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (H : Subgroup (fullTowerGaloisGroup k L A l))
    (hO : IsOpen (H : Set (fullTowerGaloisGroup k L A l))) : IsOpen ((partnerSubgroup₂ al H : Subgroup _) : Set (fullTowerGaloisGroup k' L' A' l)) := by
  have e : ((partnerSubgroup₂ al H : Subgroup _) : Set (fullTowerGaloisGroup k' L' A' l)) = al '' (H : Set _) := by
    ext y; simp [partnerSubgroup₂]; rfl
  rw [e]
  exact al.toHomeomorph.isOpenMap _ hO

theorem layerPlaceBijectionDataAt_of_isOpen_normal (hB : LayerPlaceBijection) (hS : LayerConstantsFunField) (hP : PlaceBijectionKeepsPrincipal) (hC : LayerKummerCovers) :
    ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l), towerPairHypotheses p l k L A k' L' A' al →
    TowerKummerRelationProps al z z' → matchesPlacesByInertia al be → TowerPlaceMatchingProps al z z' be → KeepsPrincipalDivisorsOnLayers al be →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) → H.Normal → LayerPlaceBijectionDataAt al be H := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hH hK hb hA hL H hO hN
  obtain ⟨hp, hl, hlp, hs, hs', -, -⟩ := id hH
  obtain ⟨bH, hW⟩ := hB p l k L A k' L' A' al z z' be hH hb hA H hO
  obtain ⟨c1, n1, a1, f1⟩ := hS p l k L A hp hl hlp hs H hO
  obtain ⟨c2, n2, a2, f2⟩ := hS p l k' L' A' hp hl hlp hs' (partnerSubgroup₂ al H) (partnerSubgroup_isOpen al H hO)
  refine ⟨bH, ?_, hW⟩
  exact
    { prime := hl
      char_eq := c1.trans c2.symm
      char_ne := n1
      char_ne' := n2
      closed := a1
      closed' := a2
      fun_field := f1
      fun_field' := f2
      memPrincipalIff := hP p l k L A k' L' A' al be hH hL H hO bH hW
      cov := hC p l k L A k' L' A' al z z' be hH hK hb hA hL H hO hN bH hW }

def LayerMapsEquivariant : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l)
      (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l) th, towerPairHypotheses p l k L A k' L' A' al → matchesPlacesByInertia al be →
      LayerMapsKeepPlaces al be th → ∀ (g : fullTowerGaloisGroup k L A l) (H : Subgroup (fullTowerGaloisGroup k L A l)) hH hN (x y : fixedLayer H),
        (y : maximalProLExtension k L A l) = g (x : maximalProLExtension k L A l) → al g (th H hH hN x) = th H hH hN y

def LayerMapsTowerCompatible : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l)
      (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l) th, towerPairHypotheses p l k L A k' L' A' al → matchesPlacesByInertia al be →
      LayerMapsKeepPlaces al be th →
      (∀ (g : fullTowerGaloisGroup k L A l) (H : Subgroup (fullTowerGaloisGroup k L A l)) hH hN (x y : fixedLayer H),
        (y : maximalProLExtension k L A l) = g (x : maximalProLExtension k L A l) → al g (th H hH hN x) = th H hH hN y) →
      ∀ (H₁ H₂ : Subgroup (fullTowerGaloisGroup k L A l)) h₁ h₂ n₁ n₂, H₁ ≤ H₂ → ∀ (x : fixedLayer H₂) (y : fixedLayer H₁),
        (x : maximalProLExtension k L A l) = y → th H₁ h₁ n₁ y = th H₂ h₂ n₂ x

theorem layerFieldMapsExist_of_kummerCovers (hB : LayerPlaceBijection) (hS : LayerConstantsFunField) (hP : PlaceBijectionKeepsPrincipal) (hC : LayerKummerCovers)
    (hE : LayerMapsEquivariant) (hT : LayerMapsTowerCompatible) : LayerFieldMapsExist :=
  layerFieldMapsExist_of_hypotheses ⟨layerPlaceBijectionDataAt_of_isOpen_normal hB hS hP hC, hE, hT⟩

end G
end PadicSections

end
