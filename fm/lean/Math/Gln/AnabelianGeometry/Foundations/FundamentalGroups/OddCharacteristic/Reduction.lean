import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.AlgebraicallyClosedConstants
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.Main
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.FromTwoSidedHypothesis
import Gln.AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.GeneratesPrincipalDivisors
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Main
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Degree
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverData.Defs

noncomputable section

namespace PadicSections
namespace G

open B

def PartnerCoverData (p l : ℕ) {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k']
    [Field F'] [Algebra k' F'] (β : HPlace k F ≃ HPlace k' F') : Prop :=
  ∀ (h : F) (A B : HDiv k F) (m j : ℕ), IsPrimeDegreePair l A B m → IsDivOf k F h (A - B) → m < l ^ j →
    ∃ (C : KummerCover k F (l ^ j) h) (f' : F') (N' : HDiv k' F') (C' : KummerCover k' F' (l ^ j) f') (g : ℤ),
      IsDivOf k' F' f' (Finsupp.domCongr β A - Finsupp.domCongr β B + ((l : ℤ) ^ j) • N') ∧
      HasRiemannRochGenus k C.E g ∧ HasRiemannRochGenus k' C'.E g ∧
      ∃ (n₁ : ℕ) (β₁ : HPlace k C.E ≃ HPlace k' C'.E) (mp₁ : WGa k C.E n₁ →+ Pic k' C'.E),
        (∃ a : ℕ, n₁ = l ^ a) ∧ p < n₁ ∧ SaCoreField p k C.E ∧ SaCoreField p k' C'.E ∧
        TIn p l n₁ β₁ mp₁ ∧
        ∃ (y : C.E) (Z B₀ : HDiv k C.E), IsDivOf k C.E y (Z - B₀) ∧ 0 ≤ Z ∧
          (∀ V, Z V = 0 ∨ B₀ V = 0) ∧ (∀ V, B₀ V = 0 ∨ B₀ V = 1) ∧ B₀ ≠ 0 ∧
          ∀ c c' : k, c ≠ c' → ∀ D : HDiv k C.E,
            IsDivOf k C.E ((y - algebraMap k C.E c) / (y - algebraMap k C.E c')) D →
            divisorEquivOfPlaceEquiv β₁ D ∈ Prin k' C'.E → ∃ z : C'.E, FunctionFieldElementDegree k' C'.E z = m

theorem partnerKummerCovers_of_partnerCoverData (p l : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hl : l.Prime) (hlp : l ≠ p)
    {k F k' F' : Type} [Field k] [Field F] [Algebra k F]
    [Field k'] [Field F'] [Algebra k' F'] (β : HPlace k F ≃ HPlace k' F')
    (hd : PartnerCoverData p l β) : PartnerKummerCovers l k F k' F' β := by
  refine ⟨fun h A B m j hAB hh hml => ?_⟩
  obtain ⟨C, f', N', C', g, hdiv, hR, hR', n₁, β₁, mp₁, hn₁, hpn, hF, hF', hT, y, Z, B₀, hy, hZ,
    hZB, hB₀, hB₀0, hz⟩ := hd h A B m j hAB hh hml
  obtain ⟨c, c', hcc, D, hD, hP⟩ :=
    saCore_holds p l n₁ k C.E k' C'.E β₁ mp₁ hp hp2 hl hlp hn₁ hpn hF hF' hT y Z B₀ hy hZ hZB hB₀ hB₀0
  exact ⟨C, f', N', C', g, hdiv, hR, hR', hz c c' hcc D hD hP⟩

theorem partnerSubgroup_isOpen_of_isOpen {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (H : Subgroup (fullTowerGaloisGroup k L A l))
    (hH : IsOpen (H : Set (fullTowerGaloisGroup k L A l))) : IsOpen (partnerSubgroup₂ al H : Set (fullTowerGaloisGroup k' L' A' l)) := by
  have e : ((partnerSubgroup₂ al H : Subgroup _) : Set (fullTowerGaloisGroup k' L' A' l)) = al.toHomeomorph '' (H : Set _) := by
    ext x; simp [partnerSubgroup₂]
  rw [e]
  exact al.toHomeomorph.isOpenMap _ hH

def LayersAreFunFieldsPrimeNeZero : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A], p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      IsAlgClosed (fullTowerLayerConstants (fixedLayer H)) ∧ IsFunField (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) ∧
        ((l : ℕ) : fullTowerLayerConstants (fixedLayer H)) ≠ 0

def LayerPlaceLiesUnderTowerPlace : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A], p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      ∀ V : layerPlace H, ∃ W : fullTowerPlace k L A l, liesOverLayerPlace H W V

def PartnerLayerPlaceBijection : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), ∀ z z' (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l), towerPairHypotheses p l k L A k' L' A' al →
    matchesPlacesByInertia al be → TowerPlaceMatchingProps al z z' be →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      ∃ β : layerPlace H ≃ layerPlace (partnerSubgroup₂ al H),
        ∀ (W : fullTowerPlace k L A l) (V : layerPlace H), liesOverLayerPlace H W V → liesOverLayerPlace (partnerSubgroup₂ al H) (be W) (β V)

def CoverDataOnEveryLayer : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), ∀ z z' (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l), p ≠ 2 → towerPairHypotheses p l k L A k' L' A' al →
    TowerKummerRelationProps al z z' → matchesPlacesByInertia al be → TowerPlaceMatchingProps al z z' be →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      ∀ β : layerPlace H ≃ layerPlace (partnerSubgroup₂ al H),
        (∀ (W : fullTowerPlace k L A l) (V : layerPlace H), liesOverLayerPlace H W V → liesOverLayerPlace (partnerSubgroup₂ al H) (be W) (β V)) →
        PartnerCoverData p l β ∧ PartnerCoverData p l β.symm

theorem layerPrincipalMatchOddChar_of (hF : LayersAreFunFieldsPrimeNeZero) (hS : LayerPlaceLiesUnderTowerPlace) (hB : PartnerLayerPlaceBijection) (hC : CoverDataOnEveryLayer) :
    LayerPrincipalMatchOddChar := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hp2 h hk hb ha H hH D D' hDD'
  obtain ⟨hp, hl, hlp, hs, hs', -, -⟩ := id h
  have hH' := partnerSubgroup_isOpen_of_isOpen al H hH
  obtain ⟨hac, hff, hlk⟩ := hF p l k L A hp hl hlp hs H hH
  obtain ⟨hac', hff', hlk'⟩ := hF p l k' L' A' hp hl hlp hs' (partnerSubgroup₂ al H) hH'
  obtain ⟨β, hβ⟩ := hB p l k L A k' L' A' al z z' be h hb ha H hH
  obtain ⟨hin, hin'⟩ := hC p l k L A k' L' A' al z z' be hp2 h hk hb ha H hH β hβ
  have hrel : D' = Finsupp.domCongr β D := by
    ext V'
    obtain ⟨V, rfl⟩ := β.surjective V'
    obtain ⟨W, hW⟩ := hS p l k L A hp hl hlp hs H hH V
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
    exact (hDD' W V (β V) hW (hβ W V hW)).symm
  have einv : ∀ X : HDiv (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H),
      Finsupp.domCongr β.symm (Finsupp.domCongr β X) = X := by
    intro X
    rw [← Finsupp.domCongr_symm]; exact (Finsupp.domCongr β).symm_apply_apply X
  have := hac
  have := hac'
  rw [hrel]
  constructor
  · intro hX
    exact domCongr_mem_principal_of_mem_principal reducedPrincipalDivisorsGenerate_holds kummerGenusLowerBound_holds primeDegreeFunctionLemma_holds primeDegreesGenerate_holds placeBijectionPreservesDegree_holds
      l hl _ _ _ _ hff hff' hlk hlk' β (partnerKummerCovers_of_partnerCoverData p l hp hp2 hl hlp β hin) D hX
  · intro hX
    have e := domCongr_mem_principal_of_mem_principal reducedPrincipalDivisorsGenerate_holds kummerGenusLowerBound_holds primeDegreeFunctionLemma_holds primeDegreesGenerate_holds placeBijectionPreservesDegree_holds
      l hl _ _ _ _ hff' hff hlk' hlk β.symm (partnerKummerCovers_of_partnerCoverData p l hp hp2 hl hlp β.symm hin') _ hX
    rw [einv] at e
    exact e

end G
end PadicSections

end
