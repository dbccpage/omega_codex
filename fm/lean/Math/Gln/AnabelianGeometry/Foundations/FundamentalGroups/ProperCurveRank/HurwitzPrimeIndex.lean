import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.HurwitzStep

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem layerPlaces_empty {S : Set (HPlace k L)} (hS : S = ∅) (H : Subgroup (towerGaloisGroup₂ k L A l S)) :
    letI := layerConstantAlgebra H
    layerPlaces₂ H = ∅ := by
  letI := layerConstantAlgebra H
  subst hS
  ext V
  simp [layerPlaces₂]

theorem hurwitz_step_unramified_index_prime (hK : TowerKummerTheory) (hT : KummerCoverHurwitzFormula) {S : Set (HPlace k L)} (hS : S = ∅)
    (hB : twBase k L A l) (z : ℕ → k) (hz : twRoots k l z) (R H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (hle : H ≤ R) (hnor : (H.subgroupOf R).Normal) (hidx : H.relIndex R = l) :
    letI := layerConstantAlgebra R
    letI := layerConstantAlgebra H
    IsFunField k (towerLayerField R) → ∀ gR : ℕ, IsGenus k (towerLayerField R) (gR : ℤ) →
      IsFunField k (towerLayerField H) ∧
      ∀ gH : ℤ, IsGenus k (towerLayerField H) gH → 2 * gH - 2 = (l : ℤ) * (2 * (gR : ℤ) - 2) := by
  letI := layerConstantAlgebra R
  letI := layerConstantAlgebra H
  intro hFR gR hgR
  have hl : l.Prime := hB.2.2.2.2.1
  have hSR := layerPlaces_empty hS R
  have hSH := layerPlaces_empty hS H
  have hfin : (layerPlaces₂ R).Finite := by rw [hSR]; exact Set.finite_empty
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
  obtain ⟨hFE, hgen, -⟩ := hT k (towerLayerField R) hfin.toFinset gR l
    ⟨hB.1, hFR, hgR, hl.one_lt.le, hB.2.2.2.2.2⟩ hl f hfU hnp D hD (layerField H)
    (layerFieldElement H y hyH) hy' hadj
  have hemp : hfin.toFinset = ∅ := by
    rw [Set.Finite.toFinset_eq_empty]; exact hSR
  refine ⟨hFE, fun gH hgH => ?_⟩
  have e := hgen gH hgH
  rw [hemp] at e
  simpa using e

end G
end PadicSections

end
