import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.OneCurveFibre

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Filter
open scoped Pointwise Matrix
theorem eventually_fibre_isCurve (pf : BaseCoordinateStatement) (dg : SmallDegreeCoordinate) (eo : ProPGrothendieck.SurfaceActionWeightCriterion.TowerUnramifiedOutside₂) (gc : ProPGrothendieck.SurfaceActionWeightCriterion.UnramifiedCoordinateStatement) (ga : ProPGrothendieck.SurfaceActionWeightCriterion.TowerActionOfCurve) (uc : ProPGrothendieck.SurfaceActionWeightCriterion.PropertyOfTowerActionAtPlace) : ForAllBaseExtensionNormalForms fun p _ _ _ W _ o _ _ _ _ _ c =>
    c → ∀ t ∈ adjoin (Qb p) W.S, Transcendental (Qb p) t → ∀ᶠ z in cofinite, ∃ V ∈ W.X.PP t {z}, V ∈ W.P ∧ o V := by
  intro p _ Y Z W K _ _ _ _ _ F D π a b c d e f g h t ht tt
  obtain ⟨T, Φ, hT⟩ := ga p Y Z W K F D π a b c d e f g h
  obtain ⟨x, B, x1, -, -, -, x2⟩ := dg W.X.Ω _ Y.g ∅ hT.1.1 Set.finite_empty
  have E := eo p Y W.X.Ω T hT.1 x B ⟨x1, fun P u n l z m => (x2 P u n l).2.2 z m⟩
  obtain ⟨C, hC, hP⟩ := pf p Y Z W t ht tt
  have e1 := (eventually_all_finset B).2 fun u _ => eventually_cofinite_mem_of_mem_PP tt u
  have e2 := (eventually_all_finset B).2 fun u _ => (eventually_all_finset B).2 fun v _ => eventually_cofinite_mem_of_mem_PP tt (u - v)⁻¹
  filter_upwards [e1, e2, hC.compl_mem_cofinite] with z k1 k2 k3
  obtain ⟨V, m⟩ := PP_singleton_nonempty tt z
  have v := (hP V (PP_mono (Set.singleton_subset_iff.2 k3) m)).1
  refine ⟨V, m, v, uc p Y Z W K F D π a b c d e f g V v (gc p Y Z W.X W.π T Φ hT x x.2 B V E m.1 (fun u n => k1 u n V m) fun u n w o q => ?_)⟩
  have := (ev_eq_zero_iff_valuation_lt_one m.1 (sub_mem (k1 u n V m) (k1 w o V m))).1 (by rw [place_ev_sub m.1 (k1 u n V m) (k1 w o V m), q, sub_self])
  exact (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 this).elim sub_eq_zero.1 fun j => (j (k2 u n w o V m)).elim
theorem forallMetabelianSurjections_of_unramified_curve (n0 : N0) (n1 : N1) (pf : BaseCoordinateStatement) (dg : SmallDegreeCoordinate) (eo : ProPGrothendieck.SurfaceActionWeightCriterion.TowerUnramifiedOutside₂) (hk : ProPGrothendieck.SurfaceActionWeightCriterion.CurveCyclotomicOnHomology) (gc : ProPGrothendieck.SurfaceActionWeightCriterion.UnramifiedCoordinateStatement) (ga : ProPGrothendieck.SurfaceActionWeightCriterion.TowerActionOfCurve) (uc : ProPGrothendieck.SurfaceActionWeightCriterion.PropertyOfTowerActionAtPlace) :
    SurfaceActionLimitTower.ForAllSurfaceExtensionsOverCurve fun _ _ _ _ _ _ _ _ d o _ _ h _ c => c → d ∧ o ∧ h :=
  n0 (fun _ _ _ _ _ _ _ _ d o _ _ h _ c _ => c → d ∧ o ∧ h) fun p _ Y Z W K _ _ _ _ _ F D π a b c d e f g h => by
    have H := eventually_fibre_isCurve pf dg eo gc ga uc p Y Z W K F D π a b c d e f g h
    refine ⟨fun t m tt ε hε => ?_, ?_, ?_⟩
    · have m' : t ∈ adjoin ℚ_[p] W.S := f ▸ m
      have m'' : t ∈ adjoin (Qb p) W.S := (adjoin_le_iff (T := (adjoin (Qb p) W.S).restrictScalars ℚ_[p])).2 (subset_adjoin (Qb p) W.S) m'
      obtain ⟨z, hz, V, v, k1, k2⟩ := ((infinite_of_mem_nhds (0 : Qb p) (Metric.ball_mem_nhds _ hε)).frequently_cofinite.and_eventually
        (H t m'' fun j => tt ((isAlgebraic_padic_iff_mem_Cs.2 (isAlgebraic_Qb_iff_mem_Cs.1 j)).tower_top K))).exists
      refine ⟨V, (e V).1 k1, k2, ⟨W.X.c z, mem_algebraicClosure_iff.2 ((isAlgebraic_padic_iff_mem_Cs.2 ⟨z, rfl⟩).tower_top K)⟩, ?_, ?_⟩
      · rw [g _ z rfl]; exact mem_ball_zero_iff.1 hz
      · exact (show W.X.ev V t = z from v.2.2) ▸ valuation_sub_placeValue_lt_one v.1 v.2.1
    · obtain ⟨t, ht, tt⟩ := exists_mem_transcendental_se W
      obtain ⟨z, V, -, k⟩ := (H t (subset_adjoin _ _ ht) tt).exists
      exact ⟨V, k⟩
    · obtain ⟨T, Φ, hT⟩ := ga p Y Z W K F D π a b c d e f g h
      exact (n1 p Y Z W K F D π a b c d e f g).2.2.2.2 (hk p Y Z W.X W.π T Φ hT)
theorem almost_all_fibres_of_tower_action : ProPGrothendieck.SenTheoryCharts.PlaceValuesAndConjugacy → ProPGrothendieck.SurfaceActionWeightCriterion.N0 → ProPGrothendieck.SurfaceActionWeightCriterion.N1 → ProPGrothendieck.SurfaceActionWeightCriterion.F1 → ProPGrothendieck.SurfaceActionWeightCriterion.BaseCoordinateStatement → ProPGrothendieck.SurfaceActionWeightCriterion.SmallDegreeCoordinate → ProPGrothendieck.SurfaceActionWeightCriterion.TowerUnramifiedOutside₂ → ProPGrothendieck.SurfaceActionWeightCriterion.CurveCyclotomicOnHomology → ProPGrothendieck.SurfaceActionWeightCriterion.UnramifiedCoordinateStatement → ProPGrothendieck.SurfaceActionWeightCriterion.TowerActionOfCurve → ProPGrothendieck.SurfaceActionWeightCriterion.PropertyOfTowerActionAtPlace → ProPGrothendieck.SurfaceActionLimitTower.FV := by
  intro _ n0 n1 f1 pf dg eo hk gc ga uc p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 c
  obtain ⟨d, o, h⟩ := forallMetabelianSurjections_of_unramified_curve n0 n1 pf dg eo hk gc ga uc p K Ω Q E F D g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 c
  have H := f1 p K Ω Q E F D g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 o
  exact ⟨d, o, H.1, H.2, h⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
