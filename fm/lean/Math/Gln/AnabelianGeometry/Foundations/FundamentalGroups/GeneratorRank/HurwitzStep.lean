import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.KummerStep
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.LayerGenerator
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.PlacesInLayers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.RankGenusFormula
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem layer_hurwitz_step (hK : TowerKummerTheory) (hT : KummerCoverHurwitzFormula) {S : Set (HPlace k L)}
    (hB : twBase k L A l) (z : ℕ → k) (hz : twRoots k l z) (R H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (hle : H ≤ R) (hnor : (H.subgroupOf R).Normal) (hidx : H.relIndex R = l) :
    letI := layerConstantAlgebra R
    letI := layerConstantAlgebra H
    IsFunField k (towerLayerField R) → ∀ (hfin : (layerPlaces₂ R).Finite), 1 ≤ (layerPlaces₂ R).ncard →
      ∀ gR : ℕ, IsGenus k (towerLayerField R) (gR : ℤ) →
      IsFunField k (towerLayerField H) ∧ (layerPlaces₂ H).Finite ∧ (layerPlaces₂ R).ncard ≤ (layerPlaces₂ H).ncard ∧
      ∀ gH : ℤ, IsGenus k (towerLayerField H) gH →
        2 * gH - 2 + ((layerPlaces₂ H).ncard : ℤ) = (l : ℤ) * (2 * (gR : ℤ) - 2 + ((layerPlaces₂ R).ncard : ℤ)) := by
  letI := layerConstantAlgebra R
  letI := layerConstantAlgebra H
  intro hFR hfin hs1 gR hgR
  have hl : l.Prime := hB.2.2.2.2.1
  obtain ⟨f, y, hf, hnp, hy, hsep, hyH⟩ := indexPrimeStep_exists_kummer_root hK hB z hz R H hR hH hle hnor hidx
  letI := layerFieldInclusionAlgebra hle
  letI := layerFieldConstAlgebra H
  haveI := isScalarTower_constants_layers₂ hle
  have hadj := adjoin_layer_generator hle (Subgroup.isClosed_of_isOpen R hR) y hyH hsep
  have hfU : f ∈ twU k (towerLayerField R) hfin.toFinset l := (mem_unitsDivisible_toFinset_iff hfin l f).2 hf
  obtain ⟨D, hD, -⟩ := id hfU
  have hy' : layerFieldElement H y hyH ^ l = algebraMap (towerLayerField R) (layerField H) (f : towerLayerField R) := by
    have : (show towerLayerField H from layerFieldElement H y hyH) ^ l =
        (show towerLayerField H from algebraMap (towerLayerField R) (layerField H) (f : towerLayerField R)) :=
      Subtype.ext (by rw [IntermediateField.coe_pow, layerFieldElement_val, coe_algebraMap_layer]; exact hy)
    exact this
  obtain ⟨hFE, hgen, hcnt⟩ := hT k (towerLayerField R) hfin.toFinset gR l
    ⟨hB.1, hFR, hgR, hl.one_lt.le, hB.2.2.2.2.2⟩ hl f hfU hnp D hD (layerField H)
    (layerFieldElement H y hyH) hy' hadj
  have hset : {W : HPlace k (layerField H) |
      twOverS k (towerLayerField R) hfin.toFinset (layerField H) W.1} = layerPlaces₂ H :=
    Set.ext (places_over_places_of_le hle hfin)
  rw [hset] at hcnt
  have hcnt' : ((layerPlaces₂ H).ncard : ℤ) = (l : ℤ) * (hfin.toFinset.card : ℤ) -
      ((l : ℤ) - 1) * ((hfin.toFinset.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℤ) := hcnt
  have hr := Finset.card_filter_le hfin.toFinset (fun V => ¬ (l : ℤ) ∣ D V)
  have hsR : (layerPlaces₂ R).ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
  have hl2 : (2 : ℤ) ≤ l := by exact_mod_cast hl.two_le
  have hge : (layerPlaces₂ R).ncard ≤ (layerPlaces₂ H).ncard := by
    zify
    rw [hcnt', hsR]
    have : ((Finset.filter (fun V => ¬ (l : ℤ) ∣ D V) hfin.toFinset).card : ℤ) ≤
      (hfin.toFinset.card : ℤ) := by exact_mod_cast hr
    nlinarith
  refine ⟨hFE, Set.finite_of_ncard_pos (by omega), hge, fun gH hgH => ?_⟩
  have e := hgen gH hgH
  rw [hcnt', hsR]
  linear_combination e

end G
end PadicSections

end
