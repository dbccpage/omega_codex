import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.FirstOrderClass

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Asymptotics ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion Topology AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {V V' : A.P} {l c d : Y.Q → ℂ_[p]} {f G : X.Ω}
theorem eventually_norm_eval_le_of_mem_fibreSums (o : f ∈ A.LayerFunctionSet ⊤) (m : f ∈ V.1) : ∃ K : ℝ, ∀ᶠ W : A.P in j3F V, f ∈ W.1 ∧ ‖X.ev W f‖ ≤ K := by
  have ht := A.mp.rc.1
  obtain ⟨ρ, b, s⟩ := exists_sheet_of_openSubgroup V ⊤
  obtain ⟨δ, d0, hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (((eventually_cofinite.1 (eventually_cofinite_mem_of_mem_PP ht f)).subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds
    (show X.ev V A.t ∉ _ \ {X.ev V A.t} from fun a => a.2 rfl))
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min d0 (norm_pos_iff.2 s.1))
  rw [lt_min_iff] at r1
  have h := (padicSimpson_areEdgeRepresentatives p X Y.odd).2.2 _ _ _ _ _ _ s _ s.2.1 r (norm_pos_iff.1 r0) r1.2.le
  have y : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V r b, f ∈ W := fun W w => by
    by_cases e : X.ev W A.t = X.ev V A.t
    · obtain ⟨q, hq, rfl⟩ := (((ev_holds₂ p X Y.odd).2 _ ht).2.1 _).2 V ⟨V.2.1, V.2.2.1, rfl⟩ W ⟨w.1.1, w.1.2.1, e⟩
      exact (mem_smul_and_ev_smul_eq_of_fixed hq V.2.1 (o q (h.2.2.2.2 q hq V h.2.1 w)) m).1
    · exact by_contra fun n => hδ (Metric.closedBall_subset_closedBall r1.1.le w.1.2.2) ⟨fun a => n (a W ⟨w.1.1, w.1.2.1, rfl⟩), e⟩
  obtain ⟨β, hβ⟩ : ∃ β, ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → b ∈ W → β ∈ W ∧ (‖X.ev W b‖ = 1 → ‖X.ev W β‖ = 1) ∧ (‖X.ev W b‖ < 1 → β * f ∈ W) := by
    by_cases hb : IsAlgebraic (Qb p) b
    · obtain ⟨a, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 hb
      have := s0_one h.2.1.2
      rw [placeValue_const h.2.1.1.1] at this
      exact ⟨1, fun W v _ => ⟨one_mem _, fun _ => by rw [placeValue_one v, norm_one], fun l => absurd this (placeValue_const v a ▸ l).ne⟩⟩
    · exact s0_den hb f
  obtain ⟨U, -, -, hU⟩ := exists_norm_eval_max_on_circle Y.odd ht h.1 fun W m => (s0_val h W m).2.elim (hβ W m.1 (s0_val h W m).1).2.2 fun l => mul_mem (hβ W m.1 (s0_val h W m).1).1 (y W ⟨m, l⟩)
  refine ⟨_, ⊤, r, b, h, fun W w => ⟨y W w, le_trans ?_ (hU W w.1)⟩⟩
  have := hβ W W.2.1 (s0_val h W w.1).1
  rw [place_ev_mul W.2.1 this.1 (y W w), norm_mul, this.2.1 (s0_one w.2), one_mul]
theorem parameter_sub_const_mem_fibreSums : A.t - X.c (X.ev V A.t) ∈ A.LayerFunctionSet ⊤ := fun s a => by rw [map_sub, mem_Fx_singleton_iff.1 (A.mp.ft a.1), mem_Fx_Cs_iff.1 (A.mp.rc.2.2.1 a.1)]
variable (lw : A.Lw ⊤ G) (G0 : G ≠ 0) (hG : ∀ W, A.bz 1 l W = X.ev W G)
include lw G0
include hG in
theorem pow_div_not_mem_of_isJetCoefficient_zero {n : ℕ} (a : isJetCoefficient V 1 l n 0) : (A.t - X.c (X.ev V A.t)) ^ n / G ∉ V.1 := fun m => by
  obtain ⟨K, k⟩ := eventually_norm_eval_le_of_mem_fibreSums (fun s o => by rw [map_div₀, map_pow, parameter_sub_const_mem_fibreSums s o, lw.1 s o]) m
  refine isLittleO_irrefl frequently_localParameterAt_pow_ne_zero ((IsBigO.of_bound K (k.mono fun W w => ?_)).trans_isLittleO a)
  have u := sub_mem W.2.2.1 (c_mem_valuationSubring W.2.1 (X.ev V A.t))
  have := place_ev_mul W.2.1 w.1 (lw.2.1 W)
  rw [div_mul_cancel₀ _ G0, place_ev_pow W.2.1 u, place_ev_sub W.2.1 W.2.2.1 (c_mem_valuationSubring W.2.1 _), placeValue_const W.2.1] at this
  rw [zero_mul, sub_zero, hG, norm_pow, localParameterAt₂, PadicComplex.norm_extends, PadicComplex.norm_extends, ← norm_pow, this]
  exact norm_mul_le_mul_of_le_of_le w.2 le_rfl
theorem card_zeros_add_two_le_two_mul_genus (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) {h : ℕ} {x : Ix h → Y.Q} (fr : Y.IsSurfaceSystemOf ⊤ x) {I : Type} [Fintype I] (V : I → A.P) (d : I → ℕ)
    (o : ∀ n, (A.t - X.c (X.ev (V n) A.t)) ^ d n / G ∉ (V n).1) (ij : ∀ n m, A.AreConjugatePlaces₂ ⊤ (V n) (V m) → d n = d m → n = m) : Fintype.card I + 2 ≤ h + h := by
  classical
  have hp := Y.odd
  obtain ⟨L, hL, gn⟩ := fr.2.elim fun _ k => exists_layer_field_genus_of_isProPSurfaceGroup tg nc fr.1 k.2
  have := isAlgebraic_of_gn gn
  obtain ⟨_, _, _, rfl⟩ := gn
  have tL : A.t ∈ L := hL.ge fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)
  have fx : X.PointwiseFixingSubgroup L = co_sub A.mp (⊤ : OpenSubgroup Y.Q).toSubgroup := hL ▸ fx_LO_eq_co_sub hp ⊤
  obtain ⟨ht, k2⟩ := eigenvector_mul_regular_iff_mem_differentials hp nc (O := ⊤) hL (M := 0) one_ne_zero (h := 1) (D := 0) (by simp) (by simp [ord_one]) tL
  let τ : L := ⟨A.t, tL⟩
  have rc : IsUnramifiedContinuousRep X τ.1 A.B (X.PointwiseFixingSubgroup L) (n := 0) 1 := fx ▸ co_rc0 A.mp ⊤
  obtain ⟨g, rfl⟩ : ∃ g : L, g.1 = G := ⟨⟨G, hL.ge lw.1⟩, rfl⟩
  have g0 : g ≠ 0 := fun e => G0 (by simp [e])
  have w := ((mem_formSubspaceOfDivisor_iff _ _).1 ((k2 g).1 (by rw [one_mul]; exact lw.2))).resolve_left (mul_ne_zero g0 ht)
  choose P hP using fun n => (pl_iff_exists_place_comap_eq₂ (L := L) (V n).1).1 (V n).2.1
  have lt : ∀ n, d n < formOrder₂ (P n) (g * dx (Qb p) L τ) := fun n => by
    obtain ⟨u, a, u0, -, b⟩ := i4_fin (hP n) rc.1 (V n).2.1 (V n).2.2.1
    have ur := basePoints_aux (hP n) hp rc (V n).2
    have := mt (i4_mem (hP n) (u ^ d n / g)).2 (by simpa [a] using o n)
    rw [ord_div _ (pow_ne_zero _ u0) g0, ord_pow, show ord (P n) u = 1 by omega] at this
    rw [ordw_mul_eq_ord_add_ordw _ g0 ht, ur]
    omega
  have := deg_mono (D := ∑ n, Finsupp.single (P n) 1) (E := dw (Qb p) (g * dx (Qb p) L τ)) fun R => by
    have := Finset.card_le_card_of_injOn (s := {n | P n = R}) (t := Finset.range (formOrder₂ R (g * dx (Qb p) L τ)).toNat) d
      (fun n m => by have := lt n; rw [(Finset.mem_filter.1 m).2] at this; simp; omega) fun n a m b => ij n m (by
        obtain ⟨s, s1, s2⟩ := (comap_eq_comap_iff_exists_smul_eq (L := L) (V n).1 (V m).1).1 (by rw [hP, hP, (Finset.mem_filter.1 a).2, (Finset.mem_filter.1 b).2])
        exact ⟨s, fx.le s1, s2⟩)
    have w := w R
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, form_divisor_apply_eq_formOrder, Finset.card_range, Finsupp.zero_apply, τ] at *
    omega
  rw [deg_sum_single_one_eq_card, deg_form_divisor_eq_two_genus_sub_two (mul_ne_zero g0 ht), Finset.card_univ] at this
  omega
omit G0
include hG
theorem exists_sheet_norm_corner_le (D : IsFirstOrderDeformation₂ 1 l c d) (b0 : A.bz 1 c = 0) (cj : A.AreConjugatePlaces₂ ⊤ V V') (h : (fun W => A.co 1 l c d W * localParameterAt₂ V W) =o[j3F V] A.bz 1 l) {η : ℝ} (η0 : 0 < η) :
    ∃ ρ b, A.LayerPlaceCondition ⊤ V' ρ b ∧ ∀ U, A.IsNearbyPlace V' ρ b U → ‖A.co 1 l c d U‖ * ‖localParameterAt₂ V' U‖ ≤ η * ‖X.ev U G‖ := by
  obtain ⟨K, k⟩ := isCompact_univ.exists_bound_of_continuousOn D.1.2.1
  obtain ⟨N, ρ₁, b₁, h₁, h⟩ := isLittleO_iff.1 h η0
  obtain ⟨ρ, b, s⟩ := exists_sheet_of_openSubgroup V ⊤
  obtain ⟨r, r1, a, o⟩ := exists_small_sheet_inf s h₁ (lt_min (norm_pos_iff.2 s.1) (show 0 < η / (|K| + 1) by positivity))
  rw [le_min_iff, le_div_iff₀ (by positivity)] at r1
  have u := (padicSimpson_areEdgeRepresentatives p X Y.odd).2.2 _ _ _ _ _ _ s _ s.2.1 r a.1 r1.1
  have v : ∀ W, A.IsNearbyPlace V r b W → ‖A.co 1 l c d W‖ * ‖localParameterAt₂ V W‖ ≤ η * ‖X.ev W G‖ := fun W m => by
    obtain ⟨U, u, e'⟩ := (a.2.2.2.1 _ m.1.2.2).2.1
    obtain ⟨q, hq, e⟩ := (((ev_holds₂ p X Y.odd).2 _ A.mp.rc.1).2.1 _).2 U ⟨u.1.1, u.1.2.1, e'⟩ W ⟨m.1.1, m.1.2.1, rfl⟩
    lift U to A.P using mem_unmarked_places_of_mem_sheet a u
    have mq := s.2.2.2.2 q hq U (o U u).1 (e ▸ ⟨PP_mono (Metric.closedBall_subset_closedBall r1.1) m.1, m.2⟩)
    have hρ := representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_three D) ⊤
    have w := h U (o U u).2
    simp only [Cu.co, Pi.one_apply, one_mul, Set.mem_ofPred_eq] at hρ w ⊢
    have f := congrFun (congrFun (th_smul_mul_eq_mul_th fieldNaturality_holds Y.odd U.2 hρ mq (mem_Fx_insert_Cs_iff.1 hq).1) 0) 2
    rw [e, th_upper_unipotent_three fieldNaturality_holds Y.odd W.2 hρ, th_upper_unipotent_three fieldNaturality_holds Y.odd U.2 hρ, show cr X A.t 1 (fun s => c (A.π s)) U = 0 from congrFun b0 U, show cr X A.t 1 (fun s => l (A.π s)) W = _ from hG W] at f
    simp [Matrix.mul_apply, Fin.sum_univ_three] at f
    have v := (mem_smul_and_ev_smul_eq_of_fixed hq U.2.1 (lw.1 q mq) (lw.2.1 U)).2
    rw [hG, ← v, e, localParameterAt₂, e'] at w
    rw [eq_sub_of_add_eq' f, ← norm_mul, sub_mul, ← PadicComplex.norm_extends]
    refine ultrametric_norm_sub_le_of_le_of_le w ?_
    rw [mul_assoc, mul_comm]
    exact norm_mul_le_mul_of_le_of_le ((norm_mul_le_mul_of_le_of_le ((k _ trivial).trans ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))) (norm_localParameterAt_le_radius m)).trans (by rw [mul_comm]; exact r1.2)) le_rfl
  obtain ⟨q, a, e⟩ := cj
  have g := fun f => ev_smul_apply_of_fixes_c (f := f) V.2.1 (mem_Fx_Cs_iff.1 (A.mp.rc.2.2.1 a.1))
  have e1 := g _ V.2.2.1
  have e2 := g _ (s0_val u V u.2.1.1).1
  rw [e, mem_Fx_singleton_iff.1 (A.mp.ft a.1)] at e1
  rw [e, u.2.2.1 q a] at e2
  refine ⟨r, b, ?_⟩
  simp only [Cu.LayerPlaceCondition, Cu.IsNearbyPlace, IsSheetOverDisc, PadicSimpsonCocycles.SheetPlacesOverDisc, localParameterAt₂, e1] at u v ⊢
  exact ⟨⟨u.1, ⟨⟨V'.2.1, V'.2.2.1, e1 ▸ u.2.1.1.2.2⟩, e2 ▸ u.2.1.2⟩, u.2.2⟩, v⟩
end ProPGrothendieck.HyperbolicCurves
