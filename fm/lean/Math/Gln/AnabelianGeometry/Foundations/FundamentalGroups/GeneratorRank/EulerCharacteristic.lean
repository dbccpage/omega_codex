import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.OpenSubgroupInduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.HurwitzStep
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.BaseLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def layerGenusFormula {S : Set (HPlace k L)} (gL : ℕ) (H : Subgroup (towerGaloisGroup₂ k L A l S)) : Prop :=
  letI := layerConstantAlgebra H
  IsFunField k (towerLayerField H) ∧ (layerPlaces₂ H).Finite ∧ S.ncard ≤ (layerPlaces₂ H).ncard ∧
    ∃ g : ℕ, IsGenus k (towerLayerField H) (g : ℤ) ∧
      2 * (g : ℤ) - 2 + ((layerPlaces₂ H).ncard : ℤ) =
        (H.index : ℤ) * (2 * (gL : ℤ) - 2 + (S.ncard : ℤ))

theorem layerGenusFormula_of_isOpen (hK : TowerKummerTheory) (hT : KummerCoverHurwitzFormula) (S : Set (HPlace k L))
    (hB : twBase k L A l) (z : ℕ → k) (hz : twRoots k l z) (hS : S.Finite) (hS1 : 1 ≤ S.ncard)
    (gL : ℕ) (hgL : IsGenus k L (gL : ℤ)) :
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) → layerGenusFormula gL H := by
  haveI := hB.1
  have hl : l.Prime := hB.2.2.2.2.1
  haveI := (compact_totallyDisconnected_towerGroup k L A l S).1
  refine open_subgroup_induction_relIndex_prime hl (fun N hN hNo => towerGroup_open_normal_index_eq_pow k L A l S hl N hN hNo) _ ?_ ?_
  · obtain ⟨hF, hfin, hcard, hg⟩ := topLayer_genus_and_places (A := A) (l := l) S hB.1 hB.2.1 hS
    refine ⟨hF, hfin, hcard.ge, gL, hg _ hgL, ?_⟩
    rw [hcard, Subgroup.index_top]
    push_cast; ring
  · intro R H hR hH hle hnor hidx hPR
    obtain ⟨hFR, hfinR, hsR, gR, hgR, hfR⟩ := hPR
    obtain ⟨hFH, hfinH, hge, hformula⟩ :=
      layer_hurwitz_step hK hT hB z hz R H hR hH hle hnor hidx hFR hfinR (le_trans hS1 hsR) gR hgR
    letI := layerConstantAlgebra H
    obtain ⟨gH, hgH⟩ := PadicSections.K.exists_isGenus_of_isFunField k (towerLayerField H) hFH
    refine ⟨hFH, hfinH, le_trans hsR hge, gH, hgH, ?_⟩
    have e1 := hformula gH hgH
    have e2 := Subgroup.relIndex_mul_index hle
    rw [hidx] at e2
    rw [e1, ← e2, hfR]
    push_cast; ring

end G
end PadicSections

end
