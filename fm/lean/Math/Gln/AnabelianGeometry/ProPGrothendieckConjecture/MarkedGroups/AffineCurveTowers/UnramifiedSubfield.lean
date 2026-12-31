import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField)
theorem qh_et {k L : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] L) {B : Finset k} (h : IsUnramifiedOutside₄ (i M.x) B) : M.IsEtaleOutside B := fun P hP => by
  obtain ⟨V, hV⟩ := NodalCurveReduction.exists_valuationSubring_prolongation (i : M.F →+* L) P.1
  have hO : V.comap (i : M.F →+* L) = P.1 := SetLike.ext hV
  have h1 := NodalCurveReduction.valuation_sub_ev_lt_one P hP.1
  have h2 : (i : M.F →+* L) (M.x - M.κ (CoordinatisedFunctionField.ev P M.x)) = i M.x - algebraMap k L (CoordinatisedFunctionField.ev P M.x) := (map_sub i _ _).trans (congrArg _ (i.commutes _))
  have h3 := h.2 ⟨V, fun c => i.commutes c ▸ (hV _).2 (P.2.1 c), fun e => P.2.2 (eq_top_iff.2 fun z _ => (hV z).1 (e ▸ trivial))⟩ _ hP.2 (h2 ▸ (valuation_map_lt_one_iff_of_comap_eq₂ _ hO _).2 h1)
  unfold CoordinatisedFunctionField.e
  rw [if_pos hP.1]
  refine FunctionFieldAdelesRiemannRoch.ord_unif P ⟨NodalCurveReduction.x_sub_const_ne_zero _, h1, fun z hz => (valuation_map_le_iff_of_comap_eq _ hO _ _).1 ?_⟩
  exact (h3 _ ((valuation_map_lt_one_iff_of_comap_eq₂ _ hO _).2 hz)).trans_eq (congrArg _ h2.symm)
theorem qh_holds : GoodReductionMoreBranchPoints := by
  intro k Q _ _ _ _ _ _ _ _ _ T k₀ _ _ _ O π x B hπ hE hB hI R d hR
  have lv := exists_functionField_fixed_by_openSubgroup T hE.1
  obtain ⟨x, hx⟩ := x
  have uq : ∀ R', LiesOverGaussPoint O x R' → R' = R := fun R' h => SetLike.ext fun z => by
    obtain ⟨N, hN⟩ := exists_openNormalSubgroup_fixes T.lin.2 z
    obtain ⟨M, i, hm, rfl⟩ := lv N.toOpenSubgroup
    obtain ⟨Φ⟩ := NodalCurveReduction.gaussFamilyFirstStatement_holds k k₀ O π hπ M Unit (fun _ => 0) (fun _ => 1) fun _ => one_ne_zero
    have := (openImage_v_one_holds k k₀ O π hπ M B Φ hB hI (qh_et M i hE)).1
    have h1 : ∀ R', LiesOverGaussPoint O (i M.x) R' → ∃ v, Φ.R v = R'.comap i := fun R' h =>
      (Φ.all () (R'.comap i) ((ga_zero_one_iff_gs O M _).2 ((gs_map_iff (e := (i : M.F →+* T.KK)) (fun _ => Iff.rfl) i.commutes O M.x).1 h))).exists.imp fun _ h => h.2
    obtain ⟨f, rfl⟩ := (hm z).2 hN
    obtain ⟨v, e⟩ := h1 R hR
    obtain ⟨v', e'⟩ := h1 R' h
    exact SetLike.ext_iff.1 (e'.symm.trans (Subsingleton.elim v v' ▸ e)) f
  exact fun z => SetLike.ext_iff.1 (uq (R.comap (T.af d : T.KK →+* T.KK))
    ((gs_map_iff (e := (T.af d : T.KK →+* T.KK)) (fun _ => Iff.rfl) (T.lin.1 d) O x).1 (by rwa [RingHom.coe_coe, (tower_mem_fixedField_top_iff T x).1 hx]))) z
end ProPGrothendieck.MarkedSurfaceGroups
