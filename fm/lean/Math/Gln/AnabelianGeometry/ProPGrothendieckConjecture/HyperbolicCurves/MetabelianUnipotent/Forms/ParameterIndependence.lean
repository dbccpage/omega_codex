import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.NonHyperelliptic

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A A' : Cu X Y.Q} (j : A'.J = A.J) (e : A'.π = A.π)
include e
theorem forms_cross_mul_eq_of_parameter_change {l l' : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l') (V : A'.P) (h : ctP A'.t A.t A'.B A.B V) : A'.bz 1 l V * A.bz 1 l' ⟨V, h.1⟩ = A'.bz 1 l' V * A.bz 1 l ⟨V, h.1⟩ := by
  obtain ⟨w, μ, ν, h⟩ := h
  have k : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∃ x, A'.bz 1 l V = μ * x ∧ A.bz 1 l ⟨V, w⟩ = ν * x := fun l z => by
    obtain ⟨N, a, b⟩ := h _ _ _ _ (affine_matrix_cocycle_comp_openSubgroup A'.mp ⊤ z) (by rw [e]; exact affine_matrix_cocycle_comp_openSubgroup A.mp ⊤ z)
    rw [e] at b
    exact ⟨N 0 1, congrFun (congrFun a 0) 1, congrFun (congrFun b 0) 1⟩
  obtain ⟨x, a, b⟩ := k l z
  obtain ⟨x', a', b'⟩ := k l' z'
  rw [a, b, a', b']; ring
include j
theorem bz_eq_zero_iff_of_parameter_change (tg : A.IsProPGroupOfCurve₂) {l : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : A.bz 1 l = 0 ↔ A'.bz 1 l = 0 := by
  obtain ⟨M, C, k, g, -, i⟩ := tg
  have f := j_P.2.2.2.2.2.2.2.2.2.2.2.2.1 p X Y.odd
  exact (f _ _ _ _ _ A.mp X M C k _ g i ⊤ l z).symm.trans (f _ _ _ _ _ A'.mp X M C k _ g (by rwa [j, e]) ⊤ l z)
variable (nc : ∀ V, ¬ A.IsCuspPlace V) {L : IntermediateField (Qb p) X.Ω} [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) L] (hL : L = A.LayerFunctionSet ⊤) (tL : A.t ∈ L) (tL' : A'.t ∈ L)
include nc hL
theorem lw_dx_div_mul_of_lw (c : Qb p) {G : X.Ω} (h : A.Lw ⊤ G) : A'.Lw ⊤ ((c • dx (Qb p) L ⟨A.t, tL⟩ / dx (Qb p) L ⟨A'.t, tL'⟩ : L) * G) := by
  obtain ⟨-, s1, -, s2⟩ := curveData_eq_of_same_groupMap j e
  obtain ⟨d, k⟩ := dx_ne_zero_and_lw_iff_mem_ws Y.odd (A := A') (s1 ▸ nc) (s2 ▸ hL) tL'
  refine (k (_ * ⟨G, hL.ge h.1⟩)).2 ?_
  rw [mul_right_comm, div_mul_cancel₀ _ d, smul_mul_assoc, mul_comm]
  exact Submodule.smul_mem _ _ (((dx_ne_zero_and_lw_iff_mem_ws Y.odd nc hL tL).2 _).1 h)
theorem exists_const_forms_family_parameter_change (tg : A.IsProPGroupOfCurve₂) (iz : InfinitelyManyParameterValues X A'.t A'.B fun V => ctP A'.t A.t A'.B A.B V) {n : ℕ} {l : Fin n → Y.Q → ℂ_[p]} {G : Fin n → X.Ω} (li : LinearIndependent (Qb p) G)
    (sp : ∀ f, A.Lw ⊤ f ↔ f ∈ Submodule.span (Qb p) (Set.range G)) (hl : ∀ i, A.HasWeight₂ ⊤ 1 (l i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (G i)) :
    ∃ c : Qb p, c ≠ 0 ∧ ∀ i V, A'.bz 1 (l i) V = X.ev V ((c • dx (Qb p) L ⟨A.t, tL⟩ / dx (Qb p) L ⟨A'.t, tL'⟩ : L) * G i) := by
  have hp := Y.odd
  obtain ⟨s0, s1, s3, s2⟩ := curveData_eq_of_same_groupMap j e
  obtain ⟨_, _, e', l', G', -, sp', he', hl', un⟩ := weightsZeroAndOne_holds p X hp Y.Q A' (s0 tg) ⟨⊤, inferInstanceAs (⊤ : Subgroup Y.Q).Normal⟩
  have ij : Function.Injective (algebraMap (Qb p) ℂ_[p]) := RingHom.injective _
  have lg := fun i => (sp _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have : ∀ i, ∃ H, A'.Lw ⊤ H ∧ ∀ V, A'.bz 1 (l i) V = X.ev V H := fun i => by
    obtain ⟨b, h⟩ := exists_eq_sum_of_wv hp ((galoisActionAndLayers_holds p X hp _ A' (s0 tg)).2.2.1 ⊤).1 (fun i => (he' i).1) (fun i => (hl' i).1) un (s3 ▸ (hl i).1)
    refine ⟨∑ k, b k • G' k, (sp' _).2 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨b, rfl⟩), fun V => ?_⟩
    rw [bz_eq_sum_ev ⊤ he' hl' (a := 0) (b := fun k => b k) (fun u _ => by simpa using h u), (eval_sum_smul_of_mem V.2.1 b fun k => ((sp' _).2 (Submodule.subset_span ⟨k, rfl⟩)).2.1 V).2]
    simp only [PadicComplex.coe_eq, map_sum, map_mul]
  choose H h1 h2 using this
  have pr : ∀ i k, H i * G k = H k * G i := fun i k => sub_eq_zero.1 (by_contra fun o => iz ((((ev_holds₂ p X hp).2 _ A'.mp.rc.1).2.2 _ o).subset (by
    rintro _ ⟨V, v, rfl⟩ q
    have a := forms_cross_mul_eq_of_parameter_change e (hl i).1.1 (hl k).1.1 V v
    have m := fun i => (h1 i).2.1 V
    have m' : ∀ i, G i ∈ V.1 := fun i => (lg i).2.1 ⟨V, v.1⟩
    rw [h2, h2, (hl _).2, (hl _).2, ← coe_Qb_mul, ← coe_Qb_mul] at a
    refine ((valuation_eq_one_iff_mem_and_ev_ne_zero V.2.1).1 (q V ⟨V.2.1, V.2.2.1, rfl⟩)).2 ?_
    rw [place_ev_sub V.2.1 (mul_mem (m _) (m' _)) (mul_mem (m _) (m' _)), place_ev_mul V.2.1 (m _) (m' _), place_ev_mul V.2.1 (m _) (m' _), sub_eq_zero]
    exact ij a)))
  rcases isEmpty_or_nonempty (Fin n) with o | ⟨⟨o⟩⟩
  · exact ⟨1, one_ne_zero, o.elim⟩
  have g0 := li.ne_zero o
  have d := (dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL).1
  have d' := (dx_ne_zero_and_lw_iff_mem_ws hp (A := A') (s1 ▸ nc) (s2 ▸ hL) tL').1
  have tf := fun i => lw_dx_div_mul_of_lw j.symm e.symm (s1 ▸ nc) (s2 ▸ hL) tL' tL 1 (h1 i)
  generalize dx (Qb p) L ⟨A.t, tL⟩ = δ, dx (Qb p) L ⟨A'.t, tL'⟩ = δ' at *
  replace d : δ.1 ≠ 0 := by simpa using d
  replace d' : δ'.1 ≠ 0 := by simpa using d'
  have q : ∀ i, δ'.1 / δ * H o / G o * G i = δ'.1 / δ * H i := fun i => by field_simp; linear_combination pr o i
  obtain ⟨c, hc⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (isIntegral_of_smul_mem_submodule (Submodule.span (Qb p) (Set.range G)) (fun b => g0 (b.le (Submodule.subset_span ⟨o, rfl⟩)))
    (Submodule.fg_span (Set.finite_range G)) (δ'.1 / δ * H o / G o) fun f m => by
      obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m
      rw [Finset.smul_sum]
      exact Submodule.sum_mem _ fun i _ => by rw [smul_comm, smul_eq_mul, q]; exact Submodule.smul_mem _ _ ((sp _).1 (by simpa using tf i))).isAlgebraic
  have r : ∀ i, (c • δ / δ' : L) * G i = H i := fun i => by
    have := q i
    rw [← hc] at this
    rw [IntermediateField.coe_div, IntermediateField.coe_smul, Algebra.smul_def, ← c_eq_algebraMap₂]
    field_simp at this ⊢
    linear_combination this
  refine ⟨c, fun z => g0 (eq_zero_of_ev_eq_zero_off_finite ev_holds₂ hp A.mp.rc.1 A.mp.rc.2.1 fun V v => ij ?_), fun i V => by rw [r, h2]⟩
  have := (bz_eq_zero_iff_of_parameter_change j e tg (hl o).1.1).2 (funext fun V => by rw [h2, ← r, z]; simp [place_ev_zero V.2.1])
  rw [← coe_Qb_eq_algebraMap, ← (hl o).2 ⟨V, v⟩, this]; simp
theorem forms_independent_of_parameter_up_to_const (tg : A.IsProPGroupOfCurve₂) : ∃ c : Qb p, c ≠ 0 ∧ ∀ l G, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.Lw ⊤ G → (∀ V, A.bz 1 l V = X.ev V G) →
    ∀ V, A'.bz 1 l V = X.ev V ((c • dx (Qb p) L ⟨A.t, tL⟩ / dx (Qb p) L ⟨A'.t, tL'⟩ : L) * G) := by
  have hp := Y.odd
  have ht := A.mp.rc.1
  have ht' := A'.mp.rc.1
  obtain ⟨z, hz⟩ := (eventually_cofinite_mem_of_mem_PP ht A'.t).exists
  obtain ⟨z', hz'⟩ := (eventually_cofinite_mem_of_mem_PP ht' A.t).exists
  have k : ∀ {t t' : X.Ω} {z} (z'), (∀ V ∈ X.PP t {z}, t' ∈ V) → ∀ V ∈ X.PP t {z}, (t - X.c z) * (t' - X.c z') ∈ V ∧ X.ev V ((t - X.c z) * (t' - X.c z')) = 0 := fun {t t' z} z' h V v => by
    have a := sub_mem v.2.1 (c_mem_valuationSubring v.1 z)
    have b := sub_mem (h V v) (c_mem_valuationSubring v.1 z')
    exact ⟨mul_mem a b, by rw [place_ev_mul v.1 a b, place_ev_sub v.1 v.2.1 (c_mem_valuationSubring v.1 z), placeValue_const v.1, show X.ev V t = z from v.2.2, sub_self, zero_mul]⟩
  have k1 := k z' hz
  have k2 := k z hz'
  have uL := mul_mem (sub_mem tL (L.algebraMap_mem z)) (sub_mem tL' (L.algebraMap_mem z'))
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 _ ht).2.1 z).1
  have hu := transcendental_of_valuation_lt_one₂ v.1 (mul_ne_zero (sub_const_ne_zero_of_transcendental₂ ht z) (sub_const_ne_zero_of_transcendental₂ ht' z')) ((ev_eq_zero_iff_valuation_lt_one v.1 (k1 V v).1).1 (k1 V v).2)
  rw [mul_comm] at k2
  rw [← c_eq_algebraMap₂, ← c_eq_algebraMap₂] at uL
  generalize (A.t - X.c z) * (A'.t - X.c z') = u at *
  obtain ⟨S, fS, hS⟩ := tg.elim fun M ⟨_, _, g, a, _⟩ => show ∃ S : Set X.Ω, S.Finite ∧ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) = A.J from
    g.1.1.elim fun S b => ⟨S, S.finite_toSet, by rw [a, ← b, Fx_adjoin_Qb_eq_Fx_union_Cs]⟩
  have ev := ((eventually_all_finite fS).2 fun f _ => eventually_cofinite_stabilizer_fixes₂ ev_holds₂ hp hu f).and (eventually_cofinite_ne 0)
  let U : Cu X Y.Q := ⟨u, _, A.J, A.π, mp_of_stabilizers_mem nc hu ev ⟨0, fun a => a.2 rfl⟩ (hL.le uL) fun W w s a b => hS.le (mem_fixing_union_iff₂.2
    ⟨mem_Fx_iff_forall_apply_eq.2 fun f l => (not_not.1 w.2.2).1 f l W ⟨w.1, w.2.1, rfl⟩ s a b, Fx_le_Fx_of_subset (Set.subset_insert _ _) a⟩)⟩
  obtain ⟨_, _, e', l', G', li, sp, he, hl, un⟩ := weightsZeroAndOne_holds p X hp Y.Q U tg ⟨⊤, inferInstanceAs (⊤ : Subgroup Y.Q).Normal⟩
  obtain ⟨c, c0, hc⟩ := exists_const_forms_family_parameter_change (A := U) (A' := A) rfl rfl nc hL uL tL tg (forms_near_vanishing_fibre hp A.mp.rc U.mp.ft hu ev k1) li sp hl
  obtain ⟨c', c0', hc'⟩ := exists_const_forms_family_parameter_change (A := U) (A' := A') j e nc hL uL tL' tg (forms_near_vanishing_fibre hp A'.mp.rc (j.le.trans U.mp.ft) hu ev k2) li sp hl
  have lg := fun i => (sp _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have m := fun i => (lw_dx_div_mul_of_lw (A := U) (A' := A) rfl rfl nc hL uL tL c (lg i)).2.1
  have m' := fun i => (lw_dx_div_mul_of_lw (A := U) (A' := A') j e nc hL uL tL' c' (lg i)).2.1
  refine ⟨c' / c, div_ne_zero c0' c0, fun l G zl lw h V => ?_⟩
  have mw := (lw_dx_div_mul_of_lw j e nc hL tL tL' (c' / c) lw).2.1 V
  obtain ⟨⟨a, b⟩, ab, -⟩ := un l zl
  have s3 := (curveData_eq_of_same_groupMap j e).2.2.1
  have y := bz_eq_sum_ev (A := A) ⊤ (fun i => ⟨(he i).1, (bz_eq_zero_iff_of_parameter_change (A := U) (A' := A) rfl rfl tg (he i).1.1).1 (he i).2⟩) (fun i => ⟨(hl i).1, hc i⟩) ab
  rw [bz_eq_sum_ev (A := A') ⊤ (fun i => ⟨s3 ▸ (he i).1, (bz_eq_zero_iff_of_parameter_change (A := U) j e tg (he i).1.1).1 (he i).2⟩) (fun i => ⟨s3 ▸ (hl i).1, hc' i⟩) ab, ← sub_eq_zero]
  have r : (c' • dx (Qb p) L ⟨u, uL⟩ / dx (Qb p) L ⟨A'.t, tL'⟩ : L) = (c' / c) • dx (Qb p) L ⟨A.t, tL⟩ / dx (Qb p) L ⟨A'.t, tL'⟩ * (c • dx (Qb p) L ⟨u, uL⟩ / dx (Qb p) L ⟨A.t, tL⟩) := by
    have := (dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL).1
    have := (map_ne_zero (algebraMap (Qb p) L)).2 c0
    simp only [Algebra.smul_def, map_div₀]
    field_simp
  simp only [U, r, MulMemClass.coe_mul, mul_assoc] at m m' y ⊢
  generalize ((c' / c) • dx (Qb p) L ⟨A.t, tL⟩ / dx (Qb p) L ⟨A'.t, tL'⟩ : L).1 = w, (c • dx (Qb p) L ⟨u, uL⟩ / dx (Qb p) L ⟨A.t, tL⟩ : L).1 = w' at *
  refine (Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun φ => ?_
  have f : ∀ {W : X.ValuationRings} {H : _ → X.Ω} {G : X.Ω}, IsPlaceTrivialOnConstants ℚ_[p] W → (∀ i, H i ∈ W) → G ∈ W → φ (∑ i, b i * X.ev W (H i) - X.ev W G) = X.ev W (∑ i, φ (b i) • H i - X.c (φ 1) * G) := fun v a b => by
    rw [place_ev_sub v (eval_sum_smul_of_mem v _ a).1 (mul_mem (c_mem_valuationSubring v _) b), (eval_sum_smul_of_mem v _ a).2, place_ev_c_mul v _ b, map_sub, map_sum, coe_Qb_eq_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [coe_Qb_eq_algebraMap, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have := eq_zero_of_ev_eq_zero_off_finite ev_holds₂ hp ht A.mp.rc.2.1 (f := ∑ i, φ (b i) • (w' * G' i) - X.c (φ 1) * G) fun W v => by
    rw [← f v.1 (fun i => m i ⟨W, v⟩) (lw.2.1 ⟨W, v⟩), ← y ⟨W, v⟩, h, sub_self, map_zero]
  rw [f V.2.1 (fun i => m' i V) mw, ← place_ev_zero V.2.1, ← mul_zero w, ← this, mul_sub, Finset.mul_sum, mul_left_comm]
  simp only [mul_smul_comm]
end
theorem parameter_independence_holds : ExistsOtherParameter := by
  rintro p _ Y S O h x sy' ch X A tg nc rfl nh h6 W v
  have hp := Y.odd
  obtain ⟨L, hL, _, _, _, rfl⟩ := sy'.2.elim fun _ k => exists_layer_field_genus_of_isProPSurfaceGroup tg nc sy'.1 k.2
  have tL : A.t ∈ L := hL.ge fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)
  obtain ⟨-, M, fg, e1, e2, -⟩ := (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 A.t _ A.mp.rc.1 (re_le A.mp.rc A.mp.ft) (homomorphismSpace_gm_of_rc A.mp.rc)
  obtain ⟨t, tM, B, ht, fB, w, k⟩ := senTheory_pt p X hp M ∅ W fg (fun o => A.mp.rc.1 (isAlgebraic_Qb_iff_mem_Cs.2 (IntermediateField.mem_bot.1
    (o.le (e2.ge fun s m => mem_Fx_singleton_iff.1 (A.mp.ft m)))))) Set.finite_empty v id
  have m : t ∈ A.LayerFunctionSet ⊤ := fun s a => e2.le tM s a.1
  let A' : Cu X Y.Q := ⟨t, insert (X.ev W t + 1) B, A.J, A.π, mp_of_stabilizers_mem nc ht (fB.insert _) (Set.insert_nonempty _ _) m fun U u s a b =>
    e1.le ((k U (PP_mono (Set.compl_subset_compl.2 (Set.subset_insert _ _)) u)).2 s a b)⟩
  have w' : W ∈ X.PP A'.t A'.Bᶜ := ⟨v, w.2.1, fun o => o.elim (by simp [A']) w.2.2⟩
  obtain ⟨T, hT, nh'⟩ := place_eq_of_WS_single_le hp nc (O := ⊤) hL nh
  obtain ⟨c, c0, hc⟩ := forms_independent_of_parameter_up_to_const (A := A) (A' := A') rfl rfl nc hL tL (hL.ge m) tg
  refine ⟨A', (c • dx (Qb p) L ⟨A.t, tL⟩ / dx (Qb p) L ⟨A'.t, hL.ge m⟩ : L), rfl, rfl, nh_of_ws_single_separates (A := A') hp nc hL (place_eq_of_ws_single_le fun _ => finrank_riemannRoch_le_one_of_degree_two hT nh'), w', fun l => bz_eq_zero_iff_of_parameter_change (A := A) (A' := A') rfl rfl tg, fun l G z lw a => ?_⟩
  have lw' := lw_dx_div_mul_of_lw (A := A) (A' := A') rfl rfl nc hL tL (hL.ge m) c lw
  refine ⟨lw', hc l G z lw a, fun n => ?_⟩
  have := SurfaceActionWeightCriterion.isAlgebraic_of_gn (L := L) ⟨_, ‹_›, ‹_›, rfl⟩
  obtain ⟨P, hP⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) W).1 v
  obtain ⟨G, rfl⟩ : ∃ f : L, f.1 = G := ⟨⟨G, hL.ge lw.1⟩, rfl⟩
  have d := (dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL).1
  have d' := (dx_ne_zero_and_lw_iff_mem_ws (A := A') hp nc hL (hL.ge m)).1
  have c1 := (map_ne_zero (algebraMap (Qb p) L)).2 c0
  rw [← MulMemClass.coe_mul] at lw' ⊢
  rw [rg_iff_ordw_eq_zero hp nc hL tL hP lw v n, eval_ne_zero_iff_ord_mul_differential_eq_zero (A := A') hp nc hL (hL.ge m) hP lw' w', mul_right_comm, div_mul_cancel₀ _ d', Algebra.smul_def, mul_ne_zero_iff_left (div_ne_zero (mul_ne_zero c1 d) d')]
  refine and_congr_right fun g => ?_
  rw [mul_assoc, ordw_mul_eq_ord_add_ordw _ c1 (mul_ne_zero d g), ord_const, zero_add, mul_comm]
end ProPGrothendieck.HyperbolicCurves
