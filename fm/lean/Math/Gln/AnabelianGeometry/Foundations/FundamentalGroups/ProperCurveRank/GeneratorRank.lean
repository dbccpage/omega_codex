import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProperCurveRank.HurwitzChain
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.RankGenusFormula
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceBelow

noncomputable section

namespace PadicSections
namespace G

open B

theorem generator_rank_unramified_tower (hK : TowerKummerTheory) {k L A : Type} [Field k] [Field L] [Algebra k L]
    [Field A] [Algebra L A] (l : ℕ) (S : Set (HPlace k L)) (hTow : twTowHyp k L A l S)
    (hS0 : S.ncard = 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ H : Subgroup (towerGaloisGroup₂ k L A l S),
      IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) → CgD l H (2 + H.index * m) := by
  obtain ⟨hk, hCI, hF, hA, halg, hl, hl0, hHS⟩ := hTow
  have := hk
  have hB : twBase k L A l := ⟨hk, hF, hA, halg, hl, hl0⟩
  have hS : S = ∅ := (Set.ncard_eq_zero hHS.1).1 hS0
  obtain ⟨z, hz⟩ := exists_compatible_primitive_roots (k := k) hl hl0
  obtain ⟨gL, hgL⟩ := PadicSections.K.exists_isGenus_of_isFunField k L hF
  have hpos := hHS.2 gL hgL
  rw [hS0] at hpos
  push_cast at hpos
  have chain := unramifiedLayerHurwitz_of_isOpen hK kummerCoverHurwitzFormula_holds S hB z hz hS gL hgL
  refine ⟨2 * gL - 2, by omega, fun H hH => ?_⟩
  let _ := layerConstantAlgebra H
  obtain ⟨hFH, g, hg, hfor⟩ := chain H hH
  have hSH := layerPlaces_empty hS H
  have hfin : (layerPlaces₂ H).Finite := by rw [hSH]; exact Set.finite_empty
  have hc := rank_eq_two_mul_genus_add_card_sub_one hK hB z hz H hH hCI hfin g hFH hg
  have hemp : hfin.toFinset.card = 0 := by
    rw [Finset.card_eq_zero, Set.Finite.toFinset_eq_empty]; exact hSH
  rw [hemp] at hc
  have h2 : 2 ≤ 2 * gL := by omega
  have heq : 2 + H.index * (2 * gL - 2) = 2 * g + (0 - 1) := by
    zify [h2]
    simp only [zero_tsub, Nat.cast_zero, add_zero]
    linear_combination (-1 : ℤ) * hfor
  rw [heq]
  exact hc

end G
end PadicSections

end
