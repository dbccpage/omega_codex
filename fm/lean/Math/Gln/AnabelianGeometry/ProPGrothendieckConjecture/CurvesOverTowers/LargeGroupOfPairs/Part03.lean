import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.DifferenceSizes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SmallGroups.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SmallGroups.AbsoluteGroupNotSmall
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.WildIndex.RamificationBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.MatchingValues.Transport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Vertex.Values

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
theorem closedGraphTransport_holds : ClosedGraphTransport := by
  have lv := levelsRanksParameters_holds
  intro p _ X p2 A X' A' n R ⟨h, h', cl, g0, m0, n0⟩
  have b : IsTwoSidedCorrespondence A A' n R := ⟨h, h'⟩
  refine ⟨⟨h', (sb_B_swap b).2, ?_, (g0.2, g0.1), mem_swapProdSubgroup.2 m0, fun e => n0 (res_eq_one_of_mem_J ((h'.nm (g0.2, g0.1) (mem_swapProdSubgroup.2 m0)).2 e).2)⟩, fun r c e q hq k A₁ l => ?_, fun M _ 𝓕 e => existsUnique_matched_Hm b lv p2 (curveWithCusps_le_rfl A) (curveWithCusps_le_rfl A') (isMatchedSubgroupPair_group b), fun A₁ l => ?_, fun A₁' l => (isMatchedSubgroupPair_map_fst_inf_comap_snd b l).1⟩
  · convert cl.preimage continuous_swap using 1
    exact Set.ext fun z => ⟨by rintro ⟨g, m, rfl⟩; exact ⟨(g.2, g.1), mem_swapProdSubgroup.1 m, rfl⟩, fun ⟨g, m, e⟩ => ⟨(g.2, g.1), mem_swapProdSubgroup.2 m, Prod.swap_injective e⟩⟩
  · obtain ⟨A₂, l', c⟩ := exists_level_isMatchedSubgroupPair (sb_B_swap b) lv p2 l.1
    rw [ncard_Hm_eq_of_matched (sb_B_swap b) lv p2 l l' c, relIndex_J_eq_of_matched (sb_B_swap b) c, e q hq k A₂ l']
  obtain ⟨A₂, l', c⟩ := exists_level_isMatchedSubgroupPair b lv p2 l.1
  obtain ⟨S, f, e, -⟩ := A₁.lv
  obtain ⟨S', f', e', -⟩ := A₂.lv
  obtain ⟨q, N, U, hU⟩ := exists_openSubgroup_res_eq_subrelation b lv p2 l l' c f f' e e' (R₁ := R ⊓ (X.PointwiseFixingSubgroup S).prod (X'.PointwiseFixingSubgroup S')) fun _ _ => Iff.rfl
  obtain ⟨q', -, U', hU'⟩ := exists_openSubgroup_res_eq_subrelation (sb_B_swap b) lv p2 l' l (isMatchedSubgroupPair_swap c) f' f e' e (R₁ := swapProdSubgroup (R ⊓ (X.PointwiseFixingSubgroup S).prod (X'.PointwiseFixingSubgroup S'))) fun s s' => mem_swapProdSubgroup.trans (and_congr mem_swapProdSubgroup.symm and_comm)
  refine ⟨A₂, _, l', ⟨q, q', ?_, ?_⟩, inf_le_left, N⟩
  swap
  · obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen (one_mem U)
    obtain ⟨⟨_, ⟨g, m, rfl⟩, u⟩, ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 (subnormal_inf_normal_ne_bot V.2 V.1.isClosed (fun e => not_small_bot (e ▸ (smallGroupProperties_holds p p2).1 ⊤ _ (smallGroupProperties_holds p p2).2.2.1 (relIndex_ne_zero_of_isOpen_galois V.1.isOpen _))) n _ h.sn fun e => n0 (e.le ⟨g0, m0, rfl⟩))
    exact (hU g m (v u)).imp fun g' k => ⟨k.1, fun e => ne (Subtype.ext (k.2.1.symm.trans e))⟩
  refine (isClosed_and_relIndex_ne_zero_of_openSubgroup (U.comap (MonoidHom.fst _ _) continuous_fst) cl (Subgroup.map_mono inf_le_left) ?_).1
  rintro _ ⟨g, m, rfl⟩ u
  exact (hU g m u).imp fun g' h => ⟨h.1, Prod.ext h.2.1 h.2.2⟩
end ProPGrothendieck.CurvesOverTowers
