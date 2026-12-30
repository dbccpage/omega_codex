import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.PrincipalDivisors
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Main
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Main
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.OrdinarityCriterion
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNormalForm.Main
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Main02
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Degree
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.SmallCase
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Additivity
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Symmetry
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.HalfCanonicalDivisor
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Ordinarity

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

def LayersAreFunFields : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      IsAlgClosed (fullTowerLayerConstants (fixedLayer H)) ∧ IsFunField (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H)

def LayerPlaceLiesUnder : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      ∀ V : layerPlace H, ∃ W : fullTowerPlace k L A l, liesOverLayerPlace H W V

def InducedLayerPlaceBijection : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), ∀ z z' (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l),
    p = 2 → towerPairHypotheses p l k L A k' L' A' al → TowerKummerRelationProps al z z' → matchesPlacesByInertia al be →
    TowerPlaceMatchingProps al z z' be → ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      ∃ β : layerPlace H ≃ layerPlace (partnerSubgroup₂ al H),
        ∀ (W : fullTowerPlace k L A l) (V : layerPlace H), liesOverLayerPlace H W V → liesOverLayerPlace (partnerSubgroup₂ al H) (be W) (β V)

def layerKummerRelPow {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (u₀ : ℕ) : fixedLayer H → fixedLayer (partnerSubgroup₂ al H) → Prop :=
  fun f f' => TowerKummerRelation al z z' H 1 (f : maximalProLExtension k L A l)
    ((f' ^ u₀ : fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l)

def LayerKummerRelProperties : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), ∀ z z' (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l),
    p = 2 → towerPairHypotheses p l k L A k' L' A' al → TowerKummerRelationProps al z z' → matchesPlacesByInertia al be →
    TowerPlaceMatchingProps al z z' be → ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      ∀ β : layerPlace H ≃ layerPlace (partnerSubgroup₂ al H),
        (∀ (W : fullTowerPlace k L A l) (V : layerPlace H), liesOverLayerPlace H W V → liesOverLayerPlace (partnerSubgroup₂ al H) (be W) (β V)) →
        ∃ u₀ : ℕ, ¬ (l : ℤ) ∣ u₀ ∧
          (∀ f f', layerKummerRelPow al z z' H u₀ f f' → f ≠ 0 ∧ f' ≠ 0) ∧
          (∀ f : fixedLayer H, f ≠ 0 → ∃ f', layerKummerRelPow al z z' H u₀ f f') ∧
          (∀ f' : fixedLayer (partnerSubgroup₂ al H), f' ≠ 0 → ∃ f, layerKummerRelPow al z z' H u₀ f f') ∧
          (∀ f f' g g', layerKummerRelPow al z z' H u₀ f f' → layerKummerRelPow al z z' H u₀ g g' →
            layerKummerRelPow al z z' H u₀ (f * g) (f' * g')) ∧
          (∀ f f' (D : HDiv (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H))
            (D' : HDiv (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H))),
            layerKummerRelPow al z z' H u₀ f f' → IsDivOf _ _ f D → IsDivOf _ _ f' D' →
              ∃ N, D' = Finsupp.domCongr β D + (l : ℤ) • N)

def CharTwoOrdinarity : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), ∀ z z' (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l),
    p = 2 → towerPairHypotheses p l k L A k' L' A' al → TowerKummerRelationProps al z z' → matchesPlacesByInertia al be →
    TowerPlaceMatchingProps al z z' be → ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (f : fixedLayer H) (f' : fixedLayer (partnerSubgroup₂ al H)), TowerKummerRelation al z z' H 1 f f' →
      ∀ (t : fixedLayer H) (BB Df : HDiv (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H)) (t' : fixedLayer (partnerSubgroup₂ al H))
        (BB' Df' : HDiv (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H))),
        FormDivIs (dd (k := fullTowerLayerConstants (fixedLayer H)) t) (2 • BB) → IsDivOf _ _ f Df →
        FormDivIs (dd (k := fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) t') (2 • BB') → IsDivOf _ _ f' Df' →
        (∃ V, ¬ (l : ℤ) ∣ Df V) → (Ord l BB Df ↔ Ord l BB' Df')

theorem isOpen_partnerSubgroup_of_isOpen {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (H : Subgroup (fullTowerGaloisGroup k L A l))
    (hH : IsOpen (H : Set (fullTowerGaloisGroup k L A l))) : IsOpen (partnerSubgroup₂ al H : Set (fullTowerGaloisGroup k' L' A' l)) := by
  rw [Subgroup.coe_map]
  exact al.toHomeomorph.isOpenMap _ hH

theorem exists_formDivIs_fixedLayer {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    [CharP k 2] (H : Subgroup (fullTowerGaloisGroup k L A l)) (hac : IsAlgClosed (fullTowerLayerConstants (fixedLayer H)))
    (hff : IsFunField (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H)) :
    ∃ (t : fixedLayer H) (BB : HDiv (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H)),
      FormDivIs (dd (k := fullTowerLayerConstants (fixedLayer H)) t) (2 • BB) ∧ IsHalfCanonicalDivisor BB := by
  have : CharP (fixedLayer H) 2 := charP_of_injective_ringHom (RingHom.injective
    ((algebraMap L (fixedLayer H)).comp (algebraMap k L))) 2
  have : CharP (fullTowerLayerConstants (fixedLayer H)) 2 :=
    RingHom.charP (fullTowerLayerConstants (fixedLayer H)).subtype Subtype.val_injective 2
  haveI := hac
  exact exists_exact_differential_even_divisor hff

theorem layerPrincipalMatchCharTwo_of (hF : LayersAreFunFields) (hSu : LayerPlaceLiesUnder) (hBe : InducedLayerPlaceBijection) (hRel : LayerKummerRelProperties)
    (hBO : CharTwoOrdinarity) : LayerPrincipalMatchCharTwo := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hp2 h hk hb ha H hHo D D' hDD'
  have h0 := h
  obtain ⟨hp, hl, hlp, hs1, hs2, -, -⟩ := h0
  subst hp2
  have hl2 : l ≠ 2 := hlp
  haveI : CharP k 2 := hs1.2.1
  haveI : CharP k' 2 := hs2.2.1
  have hHo' := isOpen_partnerSubgroup_of_isOpen al H hHo
  obtain ⟨hac1, hff1⟩ := hF 2 l k L A hp hl hlp hs1 H hHo
  obtain ⟨hac2, hff2⟩ := hF 2 l k' L' A' hp hl hlp hs2 (partnerSubgroup₂ al H) hHo'
  haveI := hac1
  haveI := hac2
  obtain ⟨β, hβ⟩ := hBe 2 l k L A k' L' A' al z z' be rfl h hk hb ha H hHo
  obtain ⟨u₀, hu₀, hnz, htot, htot', hmul, hdivS⟩ :=
    hRel 2 l k L A k' L' A' al z z' be rfl h hk hb ha H hHo β hβ
  obtain ⟨t, BB, ht, hBB⟩ := exists_formDivIs_fixedLayer H hac1 hff1
  obtain ⟨t', BB', ht', hBB'⟩ := exists_formDivIs_fixedLayer (partnerSubgroup₂ al H) hac2 hff2
  have hin : LIn l _ _ _ _ β (layerKummerRelPow al z z' H u₀) BB BB' := by
    refine ⟨hnz, htot, htot', hmul, hdivS, ?_⟩
    intro f f' E E' hSf hE hE' hnp
    have hOE := ordinarityFormsAgree_holds
    have hE'' := divisorOfPower_holds _ _ f' E' u₀ hE'
    have e := hBO 2 l k L A k' L' A' al z z' be rfl h hk hb ha H hHo f (f' ^ u₀) hSf t BB E t'
      BB' ((u₀ : ℤ) • E') ht hE ht' hE'' hnp
    rw [hOE, hOE, e]
    exact ordinarityUnitMultiple_holds l _ _ hl u₀ hu₀ BB' E' ⟨f', (hnz f f' hSf).2, hE'⟩
  have hrel : D' = Finsupp.domCongr β D := by
    ext V'
    obtain ⟨V, rfl⟩ := β.surjective V'
    obtain ⟨W, hW⟩ := hSu 2 l k L A hp hl hlp hs1 H hHo V
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
    exact (hDD' W V (β V) hW (hβ W V hW)).symm
  have einv : ∀ X : HDiv (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H),
      Finsupp.domCongr β.symm (Finsupp.domCongr β X) = X := by
    intro X
    rw [← Finsupp.domCongr_symm]; exact (Finsupp.domCongr β).symm_apply_apply X
  rw [hrel]
  constructor
  · intro hX
    exact domCongr_mem_prin_of_mem_prin reducedPrincipalDivisorsGenerate_holds ordinarityCriterion_holds (existsNormalFormAvoiding_of existsReducedDivisorThroughPlace_holds) nonprincipalTranslateSeparates_holds nonzeroFunctionHasDivisor_holds
      principalDivisorDegreeZeroAlgClosed_holds placeBijectionPreservesDegree_holds normalFormPullback_holds placeBijectionPreservesReduced_holds normalFormAddReduced_holds
      normalFormFirstRoundedSum_holds normalFormCoprimeCoefficient_holds l hl hl2 _ _ _ _ hff1 hff2 β _ BB BB' hBB hBB' hin D hX
  · intro hX
    have e := domCongr_mem_prin_of_mem_prin reducedPrincipalDivisorsGenerate_holds ordinarityCriterion_holds (existsNormalFormAvoiding_of existsReducedDivisorThroughPlace_holds) nonprincipalTranslateSeparates_holds nonzeroFunctionHasDivisor_holds
      principalDivisorDegreeZeroAlgClosed_holds placeBijectionPreservesDegree_holds normalFormPullback_holds placeBijectionPreservesReduced_holds normalFormAddReduced_holds
      normalFormFirstRoundedSum_holds normalFormCoprimeCoefficient_holds l hl hl2 _ _ _ _ hff2 hff1 β.symm _ BB' BB hBB' hBB
      (swapSidesOfInputs_holds l _ _ _ _ β _ BB BB' hin) _ hX
    rw [einv] at e
    exact e

end G
end PadicSections

end
