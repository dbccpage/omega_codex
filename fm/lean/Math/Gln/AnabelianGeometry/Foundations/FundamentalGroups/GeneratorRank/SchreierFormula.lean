import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.EulerCharacteristic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.RankGenusFormula
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G

open B

theorem towerGroup_insert_schreier_rank_formula (hK : TowerKummerTheory) (hT : KummerCoverHurwitzFormula) {k L A : Type} [Field k] [Field L]
    [Algebra k L] [Field A] [Algebra L A] (l : ℕ) (S : Set (HPlace k L)) (x : HPlace k L)
    (hTow : twTowHyp k L A l S) (hx : x ∉ S) (z : ℕ → k) (hz : twRoots k l z) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ H : Subgroup (towerGaloisGroup₂ k L A l (insert x S)),
      IsOpen (H : Set (towerGaloisGroup₂ k L A l (insert x S))) → CgD l H (H.index * (d - 1) + 1) := by
  obtain ⟨hk, hCI, hF, hA, halg, hl, hl0, hHS⟩ := hTow
  haveI := hk
  have hB : twBase k L A l := ⟨hk, hF, hA, halg, hl, hl0⟩
  have hS' : (insert x S).Finite := hHS.1.insert x
  have hcard : (insert x S).ncard = S.ncard + 1 := Set.ncard_insert_of_notMem hx hHS.1
  obtain ⟨gL, hgL⟩ := PadicSections.K.exists_isGenus_of_isFunField k L hF
  have hpos := hHS.2 gL hgL
  have chain := layerGenusFormula_of_isOpen hK hT (insert x S) hB z hz hS' (by omega) gL hgL
  refine ⟨2 * gL + S.ncard, by omega, fun H hH => ?_⟩
  letI := layerConstantAlgebra H
  obtain ⟨hFH, hfin, hge, g, hg, hfor⟩ := chain H hH
  have hc := rank_eq_two_mul_genus_add_card_sub_one hK hB z hz H hH hCI hfin g hFH hg
  rw [← Set.ncard_eq_toFinset_card _ hfin] at hc
  rw [hcard] at hge hfor
  have h1 : 1 ≤ (layerPlaces₂ H).ncard := by omega
  have h2 : 1 ≤ 2 * gL + S.ncard := by omega
  have heq : H.index * (2 * gL + S.ncard - 1) + 1 = 2 * g + ((layerPlaces₂ H).ncard - 1) := by
    zify [h1, h2]
    push_cast at hfor
    linear_combination (-1 : ℤ) * hfor
  rw [heq]
  exact hc

end G
end PadicSections

end
