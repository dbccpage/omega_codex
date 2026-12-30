import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.ParameterIndependenceLemmas

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Classical
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q} (hp : p ≠ 2)
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
include hp
omit [T2Space Q] in
theorem logForms_cross_mul_sub_eq_zero {A' : Cu X Q} (j : A'.J = A.J) (e : A'.π = A.π) {m m'} (w : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m) (w' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m') {G H f K : X.Ω} (lG : A.Lw ⊤ G) (eG : ∀ V, A.bz 1 m V = X.ev V G)
    (lH : A'.Lw ⊤ H) (eH : ∀ V, A'.bz 1 m V = X.ev V H) (lf : A.Lw ⊤ f) (e' : ∀ V, A.bz 1 m' V = X.ev V f) (lK : A'.Lw ⊤ K) (eK : ∀ V, A'.bz 1 m' V = X.ev V K) : K * G - H * f = 0 := by
  have ij : Function.Injective (algebraMap (Qb p) ℂ_[p]) := RingHom.injective _
  have mp : IsUnramifiedContinuousMap X A'.t A'.B A.J A.π := j ▸ e ▸ A'.mp
  refine eq_zero_of_ev_eq_zero_off_finite ev_holds₂ hp mp.rc.1 (mp.rc.2.1.union (eventually_places_over_mem_compl hp A.mp.rc.1 mp.rc.1 A.mp.rc.2.1)) fun V v => ?_
  have v1 : V ∈ X.PP A'.t A'.Bᶜ := ⟨v.1, v.2.1, fun o => v.2.2 (.inl o)⟩
  have v2 : V ∈ X.PP A.t A.Bᶜ := by_contra fun o => v.2.2 (.inr fun a => o (a V ⟨v.1, v.2.1, rfl⟩))
  have a := forms_proportional_two_parameters hp (l := m ∘ A.π) (l' := m' ∘ A.π) (affine_matrix_cocycle_comp_openSubgroup A.mp ⊤ w) (affine_matrix_cocycle_comp_openSubgroup A.mp ⊤ w') (affine_matrix_cocycle_comp_openSubgroup mp ⊤ w) (affine_matrix_cocycle_comp_openSubgroup mp ⊤ w') (fun _ o => A.mp.ft o.1) (fun _ o => mp.ft o.1) A.mp.ne mp.ne V v2 v1
  have b : ∀ m, cr X A.t 1 (m ∘ A.π) V = A.bz 1 m ⟨V, v2⟩ := fun _ => rfl
  have b' : ∀ m, cr X A'.t 1 (m ∘ A'.π) V = A'.bz 1 m ⟨V, v1⟩ := fun _ => rfl
  rw [b, b, ← e, b', b', eG, eK, e', eH, ← coe_Qb_mul, ← coe_Qb_mul] at a
  have m1 : K ∈ V := lK.2.1 ⟨V, v1⟩
  have m2 : G ∈ V := lG.2.1 ⟨V, v2⟩
  have m3 : H ∈ V := lH.2.1 ⟨V, v1⟩
  have m4 : f ∈ V := lf.2.1 ⟨V, v2⟩
  have a : X.ev V G * X.ev V K = X.ev V f * X.ev V H := ij a
  rw [place_ev_sub v.1 (mul_mem m1 m2) (mul_mem m3 m4), place_ev_mul v.1 m1 m2, place_ev_mul v.1 m3 m4]
  linear_combination a
omit hp in
theorem field_div_mul_div_identities {F : Type} [Field F] {a b G H : F} (d : b ≠ 0) (g : G ≠ 0) : H * a = a / b * H / G * (G * b) ∧ ∀ K f, K * G - H * f = 0 → a / b * H / G * f = K * a / b :=
  ⟨by field_simp, fun K f h => by field_simp; linear_combination -a * h⟩
theorem order_form_eq_of_change_parameter (tg : A.IsProPGroupOfCurve₂) {L : IntermediateField (Qb p) X.Ω} [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L] [IsScalarTower (Qb p) (RatFunc (Qb p)) L] (hL : L = A.LayerFunctionSet ⊤) (tL : A.t ∈ L)
    {A' : Cu X Q} (j : A'.J = A.J) (eA : A'.π = A.π) (tL' : A'.t ∈ L) {m} (w : A.HasWeight₂ ⊤ 1 m) {G H : L} (G0 : G ≠ 0) (lG : A.Lw ⊤ G) (eG : ∀ V, A.bz 1 m V = X.ev V G) (lH : A'.Lw ⊤ H) (eH : ∀ V, A'.bz 1 m V = X.ev V H) :
    H ≠ 0 ∧ ∀ P : Place (Qb p) L, formOrder₂ P (H * dx (Qb p) L ⟨A'.t, tL'⟩) = formOrder₂ P (G * dx (Qb p) L ⟨A.t, tL⟩) := by
  obtain ⟨s0, s1, s3, s2⟩ := curveData_eq_of_same_groupMap j eA
  have H0 : H ≠ 0 := fun o => by
    obtain rfl := eq_zero_of_weight_one_of_form_eq_zero₂ hp (s0 tg) (s3 ▸ w) (funext fun V => by rw [eH, o]; simp [place_ev_zero V.2.1])
    refine G0 (Subtype.ext (eq_zero_of_ev_eq_zero_off_finite ev_holds₂ hp A.mp.rc.1 A.mp.rc.2.1 fun V v => (map_eq_zero (algebraMap (Qb p) ℂ_[p])).1 ((eG ⟨V, v⟩).symm.trans ?_)))
    simpa using congrFun (cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ ∅ (fun _ : Unit => w.1) 0).2 _
  have d := differential_parameter_ne_zero tL
  have d' := differential_parameter_ne_zero tL'
  obtain ⟨n, l, g, -, sp, h, -⟩ := exists_weight_one_basis_lifting_forms A hp tg
  obtain ⟨c, hc⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (isIntegral_of_smul_mem_submodule (Submodule.span (Qb p) (Set.range g)) (fun b => G0 (Subtype.ext (b.le ((sp _).1 lG))))
    (Submodule.fg_span (Set.finite_range g)) (dx (Qb p) L ⟨A'.t, tL'⟩ / dx (Qb p) L ⟨A.t, tL⟩ * H / G : L).1 fun f o => by
      have lf := (sp f).2 o
      obtain ⟨b, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 o
      obtain ⟨w', e'⟩ := wv_sum_smul_and_bz_eq_ev hp h b
      rw [e] at e'
      obtain ⟨K, lK, eK⟩ := exists_logForm_of_weight_one hp (s0 tg) (s3 ▸ w')
      have pr := logForms_cross_mul_sub_eq_zero hp j eA w.1 w'.1 lG eG lH eH lf e' lK eK
      obtain ⟨K, rfl⟩ : ∃ y : L, y.1 = K := ⟨⟨K, hL.ge (s2 ▸ lK.1)⟩, rfl⟩
      obtain ⟨f, rfl⟩ : ∃ y : L, y.1 = f := ⟨⟨f, hL.ge lf.1⟩, rfl⟩
      replace pr : K * G - H * f = 0 := Subtype.ext pr
      rw [smul_eq_mul, ← IntermediateField.coe_mul, (field_div_mul_div_identities d G0).2 K f pr]
      rcases eq_or_ne K 0 with rfl | K0
      · simp
      refine (sp _).1 ((logForm_iff_orders hp hL tL (div_ne_zero (mul_ne_zero K0 d') d)).2 ?_)
      rw [div_mul_cancel₀ _ d, ← s1]
      exact (logForm_iff_orders hp (s2 ▸ hL) tL' K0).1 lK).isAlgebraic
  replace hc : algebraMap _ L c = dx (Qb p) L ⟨A'.t, tL'⟩ / dx (Qb p) L ⟨A.t, tL⟩ * H / G := Subtype.ext hc
  refine ⟨H0, fun P => ?_⟩
  rw [(field_div_mul_div_identities (H := H) (a := dx (Qb p) L ⟨A'.t, tL'⟩) d G0).1, ordw_mul_eq_ord_add_ordw _ (div_ne_zero (mul_ne_zero (div_ne_zero d' d) H0) G0) (mul_ne_zero G0 d), ← hc, ord_const, zero_add]
omit hp
theorem existsModelOfSeenCusps_holds : ExistsModelOfSeenCusps := by
  intro p _ X hp Q _ _ _ _ _ _ A ⟨tg, _, rk⟩ R _ _ _ _ _ _ A₀ t0 u q se
  obtain ⟨n, l, g, G, n6, -, -, hl, -, li, -, hG, -⟩ := u5_b hp tg t0 q rk
  obtain ⟨w, h1, h2⟩ := hG ⟨0, by omega⟩
  have H0 := li.ne_zero ⟨0, by omega⟩
  obtain ⟨M, fg, fx, hL, tL, -⟩ := is_fld hp A₀ ⊤
  obtain ⟨_, gn⟩ := exists_gn_of_fg_of_ne_bot fg fun e => A₀.mp.rc.1 (isAlgebraic_Qb_iff_mem_Cs.2 (IntermediateField.mem_bot.1 (e ▸ tL)))
  obtain ⟨H, eH⟩ : ∃ f : M, f.1 = G ⟨0, by omega⟩ := ⟨⟨_, hL.ge h1.1⟩, rfl⟩
  rw [← eH] at h1 h2 H0
  obtain ⟨-, _, -, -, pl⟩ := SurfaceActionWeightCriterion.curveGroupComparison_holds p X hp M _ gn
  have := SurfaceActionWeightCriterion.isAlgebraic_of_gn gn
  obtain ⟨_, _, _, -⟩ := gn
  obtain ⟨P₀⟩ := exists_place (k := Qb p) (F := M)
  obtain ⟨τ, t1, t2⟩ := exists_function_simple_zeros_given_poles (insert P₀ ((dw (Qb p) (H * dx (Qb p) M ⟨A₀.t, tL⟩)).support ∪ (dv (Qb p) (⟨A₀.t, tL⟩ : M)).support ∪
    A₀.mp.rc.2.1.toFinset.biUnion fun b => (dv (Qb p) (⟨A₀.t, tL⟩ - algebraMap _ M b)).support)) (Finset.mem_insert_self _ _) fun P => ∃ W, A₀.IsCuspPlace W ∧ W.comap (algebraMap M _) = P.1
  have ht : Transcendental (Qb p) τ.1 := (transcendental_algebraMap_iff (algebraMap M X.Ω).injective).2 fun a => (const_of_algebraic a).elim fun c e => by
    have := t1 P₀ (Finset.mem_insert_self _ _)
    rw [e, ord_const] at this
    split_ifs at this
    omega
  have cs : ∀ W, A₀.IsCuspPlace W → τ.1 ∉ W := fun W c => by
    obtain ⟨P, hP⟩ := (pl W).1.1 c.1
    rw [i4_mem hP, t1 P (Finset.mem_insert_of_mem (Finset.mem_union.2 (or_iff_not_imp_left.2 fun o => ?_))), if_pos ⟨W, c, hP⟩]
    · simp
    have m := (i4_mem hP ⟨A₀.t, tL⟩).2 (Finsupp.notMem_support_iff.1 fun a => o (Finset.mem_union_right _ a)).ge
    obtain ⟨y, y1, -, y2, -⟩ := i4_fin (τ := ⟨A₀.t, tL⟩) hP A₀.mp.rc.1 c.1 m
    refine Finset.mem_biUnion.2 ⟨X.ev W A₀.t, (Set.Finite.mem_toFinset _).2 (by_contra fun a => notMem_unmarked_places_of_cusp c ⟨c.1, m, a⟩), Finsupp.mem_support_iff.2 ?_⟩
    rw [show ⟨A₀.t, tL⟩ - algebraMap _ M (X.ev W A₀.t) = y from Subtype.ext y1.symm, principal_divisor_apply_eq_ord]
    omega
  have mp : IsUnramifiedContinuousMap X τ (insert 1 {c | ∃ R : Place (Qb p) M, 1 < ord R (τ - algebraMap _ M c)}) A₀.J A₀.π := ⟨⟨ht, (finite_critical_values τ).insert 1, A₀.mp.rc.2.2.1, rfl, A₀.mp.rc.2.2.2.2.1, A₀.mp.rc.2.2.2.2.2.1, fun W m s a b => ⟨by
    obtain ⟨P, hP⟩ := (pl W).1.1 m.1
    obtain ⟨y, y1, -, y2, -⟩ := i4_fin hP ht m.1 m.2.1
    have : ¬ 1 < ord P y := fun o => m.2.2 (.inr ⟨P, by rwa [show τ - algebraMap _ _ (X.ev W τ) = y from Subtype.ext y1.symm]⟩)
    obtain ⟨a1, a2⟩ := mem_Fx_insert_Cs_iff.1 a
    exact (fx.le (((pl W).2 P hP).2.2.2.2.2 y ((((pl W).2 P hP).2.1 y).2 (isUnif_of_ord P (by omega))) s (mem_Fx_insert_Cs_iff.2 ⟨by rw [y1, map_sub, a1, a2], a2⟩) b)).1, rfl⟩⟩,
    fun s a => mem_Fx_singleton_iff.2 (hL.le τ.2 s ⟨a, trivial⟩), Set.insert_nonempty _ _, A₀.mp.mul, A₀.mp.con, fun V v s a b => by_contra fun c => cs V ⟨v.1, s, a, b, c⟩ v.2.1⟩
  let A₁ : Cu X R := ⟨τ, _, A₀.J, A₀.π, mp⟩
  refine ⟨A₁, rfl, rfl, fun W => ?_⟩
  by_cases c : A₀.IsCuspPlace W
  · obtain ⟨s, a, m, b, z, o⟩ := se W c
    obtain ⟨m, w, o⟩ : ∃ m, A.HasWeight₂ ⊤ 1 m ∧ u m (A₀.π s) ≠ 0 := by
      by_contra! k
      refine o (u5_ind hp tg (Φ := fun m => u m (A₀.π s)) (fun a l m x y => congrFun ((q.1 l x).2.2 a m y) _) (fun e x => ?_) k z)
      have x := weight_map_of_isInjectiveLinearOnHoms hp tg q x
      exact class_eq_zero_on_inertia_of_no_pole hp x.1 (H := 0) ⟨fun _ _ => map_zero _, fun _ => zero_mem _, by simp⟩ (fun V => by simp [form_eq_zero_of_weightZero hp t0 x, place_ev_zero V.2.1]) c.1 (by simp [place_ev_zero c.1]) a b
    have x := weight_map_of_isInjectiveLinearOnHoms hp tg q w
    obtain ⟨K, k1, k2⟩ := exists_logForm_of_weight_one hp (A := A₁) t0 x
    exact ⟨m, K, w.1, k1, fun y y' r => .inl fun e => o (class_eq_zero_on_inertia_of_no_pole hp (A := A₁) x.1 k1 k2 c.1 (fun _ _ r' => parameter_value_unique r r' ▸ e) a b), k2⟩
  obtain ⟨K, k1, k2⟩ := exists_logForm_of_weight_one hp (A := A₁) t0 w
  obtain ⟨K, rfl⟩ : ∃ f : M, f.1 = K := ⟨⟨K, hL.ge k1.1⟩, rfl⟩
  obtain ⟨K0, e⟩ := order_form_eq_of_change_parameter hp t0 hL tL (A' := A₁) rfl rfl τ.2 w (fun o => H0 (congrArg _ o)) h1 h2 k1 k2
  refine ⟨_, K, (hl _).1.1, k1, fun a a' m => ?_, k2⟩
  have v := pl_of_pm_homomorphismSpace m
  have n : W ∉ X.PP A₁.t A₁.Bᶜ := fun o => m.elim (fun e => o.2.2 e.1.2.2) fun e => e.2.1 o.2.1
  obtain ⟨P, hP⟩ := (pl W).1.1 v
  refine regular_nonvanishing_of_order_eq_zero (A := A₁) hL τ.2 hP c K0 ((e P).trans (by_contra fun o => ?_)) a a' m
  have e := t1 P (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 o))))
  rw [if_neg fun ⟨W', c', e'⟩ => let ⟨s, s1, s2⟩ := (comap_eq_comap_iff_exists_smul_eq (L := M) W' W).1 (hP.trans e'.symm); c (s2 ▸ cusp_smul₂ (fx.le s1).1 c')] at e
  have tW := (i4_mem hP τ).2 (by omega)
  refine n ⟨v, tW, ?_⟩
  rw [show X.ev W A₁.t = 0 from (ev_eq_zero_iff_valuation_lt_one v tW).2 ((i4_lt hP τ).2 (.inr e.ge))]
  rintro (o | ⟨R, o⟩)
  · exact zero_ne_one o
  · have := t2 R
    rw [map_zero, sub_zero] at o
    omega
end ProPGrothendieck.HyperbolicCurves
