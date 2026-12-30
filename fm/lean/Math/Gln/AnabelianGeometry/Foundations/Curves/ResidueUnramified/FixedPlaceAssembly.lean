import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.FixedPlaceDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.GroupIsoStatements

noncomputable section

namespace PadicSections
namespace G

open B

theorem fixedPlaces_below_reducedCusps (hPhi : LayerGaloisReductionIso) (hFun : ResidueCurveFunctionFieldGenus)
    (hNS : LayerFixedPlaceLiesOverCusp) (hE : ReductionFixedPlacesCountEq) (hI : ReductionFixedPlacesCountEqAtCusp)
    (hInj : CuspResiduePlacesDistinct) : ResidueFixedPlaceBelowCuspPlace := by
  intro hTr hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro y hy N hN σb hσb w hw hc hfix
  obtain ⟨φ, hφ⟩ := hPhi hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt N hN
    (hFun hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt).1
  obtain ⟨σ, rfl⟩ : ∃ σ, φ σ = σb := ⟨φ.symm σb, φ.apply_symm_apply σb⟩
  have hσ : σ ≠ 1 := by
    intro h; apply hσb; rw [h, map_one]
  obtain ⟨hfN, hfE, hcard⟩ := hE hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt y hy N hN
    φ hφ _ hσ
  have hIi := hI hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt y hy N hN φ hφ _ hσ
  have hinj := hInj hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt y hy
  have hNsub := hNS hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt y hy N hN _ hσ
  have hUsub : (⋃ i, layerResidueFixedPlacesOverCusp (O := O) N (φ σ) y i) ⊆ layerResidueFixedPlaces (O := O) N (φ σ) := by
    intro u hu
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hu
    exact hi.1
  have hfi : ∀ i, (layerResidueFixedPlacesOverCusp (O := O) N (φ σ) y i).Finite :=
    fun i => hfE.subset (fun u hu => hu.1)
  have hdisj : Pairwise (Function.onFun Disjoint (layerResidueFixedPlacesOverCusp (O := O) N (φ σ) y)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro u hui huj
    exact hij (hinj (hui.2.symm.trans huj.2))
  have hN1 : (layerFixedPlaces N σ).ncard ≤
      ∑ᶠ i, (layerFixedPlacesOverCusp N σ i).ncard := by
    refine le_trans (Set.ncard_le_ncard ?_ (Set.finite_iUnion fun i => hfN.subset fun v hv => hv.1))
      (Set.ncard_iUnion_le_of_finite _)
    intro v hv
    obtain ⟨i, hi⟩ := hNsub v hv
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  have hU : (⋃ i, layerResidueFixedPlacesOverCusp (O := O) N (φ σ) y i).ncard =
      ∑ᶠ i, (layerResidueFixedPlacesOverCusp (O := O) N (φ σ) y i).ncard :=
    Set.ncard_iUnion_of_finite hfi hdisj
  have hsum : ∑ᶠ i, (layerFixedPlacesOverCusp N σ i).ncard =
      ∑ᶠ i, (layerResidueFixedPlacesOverCusp (O := O) N (φ σ) y i).ncard :=
    finsum_congr hIi
  have heq : (⋃ i, layerResidueFixedPlacesOverCusp (O := O) N (φ σ) y i) = layerResidueFixedPlaces (O := O) N (φ σ) :=
    Set.eq_of_subset_of_ncard_le hUsub (by omega) hfE
  have hwE : w ∈ layerResidueFixedPlaces (O := O) N (φ σ) := by
    refine ⟨hw, hc, ?_⟩
    exact hfix
  rw [← heq] at hwE
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hwE
  refine ⟨⟨(y i).comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))),
    (hy i).2.1, (hy i).1⟩, ⟨i, rfl⟩, hi.2⟩

end G
end PadicSections
