import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.MatchedSubgroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Levels

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
section
variable {p : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {A : CurveWithCusps X} {A' : CurveWithCusps X'} {n : ℕ} {R R₁ : Subgroup (X.Au × X'.Au)}
theorem map_swap_res_comp_fst : (swapProdSubgroup R).map (X'.res.comp (MonoidHom.fst _ _)) = R.map (X'.res.comp (MonoidHom.snd _ _)) := (Subgroup.map_map ..).trans rfl
theorem map_swap_res_comp_snd : (swapProdSubgroup R).map (X.res.comp (MonoidHom.snd _ _)) = R.map (X.res.comp (MonoidHom.fst _ _)) := (Subgroup.map_map ..).trans rfl
theorem Sm_map_res_fst (sm : SmallGroupProperties) (p2 : p ≠ 2) (h : A.IsHalfIsomorphismGraph A' n R) (s : HasFewCyclicDegreePExtensions (R.map (X.res.comp (MonoidHom.fst _ _)))) (le : R₁ ≤ R) (U : OpenSubgroup (padicAbsGaloisGroup p))
    (hU : ∀ g ∈ R, X.res g.1 ∈ U → ∃ g' ∈ R₁, X.res g'.1 = X.res g.1 ∧ X'.res g'.2 = X'.res g.2) : HasFewCyclicDegreePExtensions (R₁.map (X.res.comp (MonoidHom.fst _ _))) := by
  have cl : IsClosed (R.map (X.res.comp (MonoidHom.fst _ _)) : Set (padicAbsGaloisGroup p)) := by
    have := h.sn
    cases n with
    | zero => rw [show R.map _ = ⊤ from this]; exact isClosed_univ
    | succ n => exact this.1
  exact (sm p p2).1 _ _ s (isClosed_and_relIndex_ne_zero_of_openSubgroup U cl (Subgroup.map_mono le) (by rintro _ ⟨g, m, rfl⟩ u; exact (hU g m u).imp fun g' h => ⟨h.1, h.2.1⟩)).2
end
theorem smallGraphTransport_of_smallGroupProperties (sm : SmallGroupProperties) : SmallGraphTransport := by
  have lv := levelsRanksParameters_holds
  intro p _ X p2 A X' A' n R ⟨h, h', cl, s, s'⟩
  have b : IsTwoSidedCorrespondence A A' n R := ⟨h, h'⟩
  refine ⟨⟨h', (sb_B_swap b).2, ?_, (map_swap_res_comp_fst (R := R)).symm ▸ s', (map_swap_res_comp_snd (R := R)).symm ▸ s⟩, fun r c e q hq k A₁ l => ?_, fun M _ 𝓕 e => existsUnique_matched_Hm b lv p2 (curveWithCusps_le_rfl A) (curveWithCusps_le_rfl A') (isMatchedSubgroupPair_group b), fun A₁ l => ?_, fun A₁' l => (isMatchedSubgroupPair_map_fst_inf_comap_snd b l).1⟩
  · convert cl.preimage continuous_swap using 1
    exact Set.ext fun z => ⟨by rintro ⟨g, m, rfl⟩; exact ⟨(g.2, g.1), mem_swapProdSubgroup.1 m, rfl⟩, fun ⟨g, m, e⟩ => ⟨(g.2, g.1), mem_swapProdSubgroup.2 m, Prod.swap_injective e⟩⟩
  · obtain ⟨A₂, l', c⟩ := exists_level_isMatchedSubgroupPair (sb_B_swap b) lv p2 l.1
    rw [ncard_Hm_eq_of_matched (sb_B_swap b) lv p2 l l' c, relIndex_J_eq_of_matched (sb_B_swap b) c, e q hq k A₂ l']
  obtain ⟨A₂, l', c⟩ := exists_level_isMatchedSubgroupPair b lv p2 l.1
  obtain ⟨S, f, e, -⟩ := A₁.lv
  obtain ⟨S', f', e', -⟩ := A₂.lv
  obtain ⟨q, N, U, hU⟩ := exists_openSubgroup_res_eq_subrelation b lv p2 l l' c f f' e e' (R₁ := R ⊓ (X.PointwiseFixingSubgroup S).prod (X'.PointwiseFixingSubgroup S')) fun _ _ => Iff.rfl
  obtain ⟨q', -, U', hU'⟩ := exists_openSubgroup_res_eq_subrelation (sb_B_swap b) lv p2 l' l (isMatchedSubgroupPair_swap c) f' f e' e (R₁ := swapProdSubgroup (R ⊓ (X.PointwiseFixingSubgroup S).prod (X'.PointwiseFixingSubgroup S'))) fun s s' => mem_swapProdSubgroup.trans (and_congr mem_swapProdSubgroup.symm and_comm)
  refine ⟨A₂, _, l', ⟨q, q', ?_, Sm_map_res_fst sm p2 h s inf_le_left U hU, (map_swap_res_comp_fst (R := R ⊓ (X.PointwiseFixingSubgroup S).prod (X'.PointwiseFixingSubgroup S'))) ▸ Sm_map_res_fst sm p2 h' ((map_swap_res_comp_fst (R := R)).symm ▸ s') (Subgroup.map_mono inf_le_left) U' hU'⟩, inf_le_left, N⟩
  refine (isClosed_and_relIndex_ne_zero_of_openSubgroup (U.comap (MonoidHom.fst _ _) continuous_fst) cl (Subgroup.map_mono inf_le_left) ?_).1
  rintro _ ⟨g, m, rfl⟩ u
  exact (hU g m u).imp fun g' h => ⟨h.1, Prod.ext h.2.1 h.2.2⟩
end ProPGrothendieck.CurvesOverTowers
