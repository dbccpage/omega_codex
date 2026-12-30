import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.SchreierFormula
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceBelow
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.StableSubgroups.TopologicalGenerators
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CharacterCount.Lifting
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem towerGroup_open_subgroup_rank_of_nonempty (hK : TowerKummerTheory) {k L A : Type} [Field k] [Field L] [Algebra k L]
    [Field A] [Algebra L A] (l : ℕ) (S : Set (HPlace k L)) (hTow : twTowHyp k L A l S)
    (hS1 : 1 ≤ S.ncard) :
    ∃ m : ℕ, 0 < m ∧ ∀ H : Subgroup (towerGaloisGroup₂ k L A l S),
      IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) → CgD l H (1 + H.index * m) := by
  obtain ⟨hk, hCI, hF, hA, halg, hl, hl0, hHS⟩ := hTow
  have := hk
  have hB : twBase k L A l := ⟨hk, hF, hA, halg, hl, hl0⟩
  obtain ⟨z, hz⟩ := exists_compatible_primitive_roots (k := k) hl hl0
  obtain ⟨gL, hgL⟩ := PadicSections.K.exists_isGenus_of_isFunField k L hF
  have hpos := hHS.2 gL hgL
  have chain := layerGenusFormula_of_isOpen hK kummerCoverHurwitzFormula_holds S hB z hz hHS.1 hS1 gL hgL
  refine ⟨2 * gL + S.ncard - 2, by omega, fun H hH => ?_⟩
  let _ := layerConstantAlgebra H
  obtain ⟨hFH, hfin, hge, g, hg, hfor⟩ := chain H hH
  have hc := rank_eq_two_mul_genus_add_card_sub_one hK hB z hz H hH hCI hfin g hFH hg
  rw [← Set.ncard_eq_toFinset_card _ hfin] at hc
  have h1 : 1 ≤ (layerPlaces₂ H).ncard := by omega
  have h2 : 2 ≤ 2 * gL + S.ncard := by omega
  have heq : 1 + H.index * (2 * gL + S.ncard - 2) = 2 * g + ((layerPlaces₂ H).ncard - 1) := by
    zify [h1, h2]
    linear_combination (-1 : ℤ) * hfor
  rw [heq]
  exact hc

theorem towerGroup_character_lifting_of_nonempty (hK : TowerKummerTheory) {k L A : Type} [Field k] [Field L] [Algebra k L]
    [Field A] [Algebra L A] (l : ℕ) (S : Set (HPlace k L)) (hTow : twTowHyp k L A l S)
    (hS1 : 1 ≤ S.ncard) : CgLift l (towerGaloisGroup₂ k L A l S) := by
  classical
  obtain ⟨m, hm, hH⟩ := towerGroup_open_subgroup_rank_of_nonempty hK l S hTow hS1
  have hl : l.Prime := hTow.2.2.2.2.2.1
  have := (compact_totallyDisconnected_towerGroup k L A l S).1
  have := (compact_totallyDisconnected_towerGroup k L A l S).2
  have h0 := hH ⊤ isOpen_univ
  rw [Subgroup.index_top, one_mul] at h0
  obtain ⟨xs, hxs⟩ := cgTopGen_holds l (towerGaloisGroup₂ k L A l S) (1 + m) hl
    (fun N hN hNo => towerGroup_open_normal_index_eq_pow k L A l S hl N hN hNo) h0
  let D : SdDatum l :=
    { E := towerGaloisGroup₂ k L A l S
      proL := fun N hN hNo => towerGroup_open_normal_index_eq_pow k L A l S hl N hN hNo
      fg := by
        refine ⟨Finset.univ.image xs, ?_⟩
        have hs : ((Finset.univ.image xs : Finset _) : Set (towerGaloisGroup₂ k L A l S)) = Set.range xs := by
          simp
        rw [hs]
        apply SetLike.coe_injective
        rw [Subgroup.topologicalClosure_coe, hxs.closure_eq, Subgroup.coe_top]
      r := 0
      de := 1
      c := fun i => i.elim0 }
  have hfr : freeRankFormulaByCharacters D := by
    refine ⟨1 + m, by omega, h0, fun H hHo => ?_⟩
    have := hH H hHo
    rwa [show H.index * (1 + m - 1) + 1 = 1 + H.index * m by
      rw [show 1 + m - 1 = m by omega]; ring]
  exact cgLiftE_holds l D hl hfr

end G
end PadicSections

end
