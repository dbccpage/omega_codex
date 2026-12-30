import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.SchreierFormula
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceBelow
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.StableSubgroups.TopologicalGenerators

noncomputable section

namespace PadicSections
namespace G

open B

theorem datum_schreierProperty_of_kummer_of_hurwitz (hK : TowerKummerTheory) (hT : KummerCoverHurwitzFormula) : TwFrC := by
  intro k L A _ _ _ _ _ l S x z W r Wc de c hc ht hp hf hyp
  obtain ⟨hTow, hx, hz, -⟩ := hyp
  obtain ⟨d, hd, hH⟩ := towerGroup_insert_schreier_rank_formula hK hT l S x hTow hx z hz
  refine ⟨d, hd, ?_, fun H hHo => hH H hHo⟩
  have h := hH ⊤ isOpen_univ
  rw [Subgroup.index_top, one_mul, Nat.sub_add_cancel hd] at h
  exact h

theorem towerGroup_insert_topologically_fg_of_kummer_of_hurwitz (hK : TowerKummerTheory) (hT : KummerCoverHurwitzFormula) : TowerGroupTopologicallyFG := by
  classical
  intro k L A _ _ _ _ _ l S x hTow hx
  haveI := hTow.1
  obtain ⟨z, hz⟩ := exists_compatible_primitive_roots (k := k) hTow.2.2.2.2.2.1 hTow.2.2.2.2.2.2.1
  obtain ⟨d, hd, hH⟩ := towerGroup_insert_schreier_rank_formula hK hT l S x hTow hx z hz
  have h := hH ⊤ isOpen_univ
  rw [Subgroup.index_top, one_mul, Nat.sub_add_cancel hd] at h
  haveI := (compact_totallyDisconnected_towerGroup k L A l (insert x S)).1
  haveI := (compact_totallyDisconnected_towerGroup k L A l (insert x S)).2
  obtain ⟨xs, hxs⟩ := cgTopGen_holds l (towerGaloisGroup₂ k L A l (insert x S)) d hTow.2.2.2.2.2.1
    (fun N hN hNo => towerGroup_open_normal_index_eq_pow k L A l _ hTow.2.2.2.2.2.1 N hN hNo) h
  refine ⟨Finset.univ.image xs, ?_⟩
  have hs : ((Finset.univ.image xs : Finset _) : Set (towerGaloisGroup₂ k L A l (insert x S))) =
      Set.range xs := by simp
  rw [hs]
  apply SetLike.coe_injective
  rw [Subgroup.topologicalClosure_coe, hxs.closure_eq, Subgroup.coe_top]

end G
end PadicSections

end
