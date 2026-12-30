import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Division.ChartRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.Eigenvectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Jets.NearbyPlaces

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {X : ClosedCurveField p} {k : AnnulusChart X} (M : CompletedChartRing k) {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {a : Qb p} {l c d : X.Au → ℂ_[p]}
include hp
theorem continuous_sheet_values_firstOrder (rc : IsUnramifiedContinuousRep X t B J (n := 0) 1) (ft : J ≤ X.PointwiseFixingSubgroup {t}) (tx : ∀ s ∈ X.PointwiseFixingSubgroup (insert (k.τ 0) X.ConstantField₃), s t = t) (hY : k.Y0 ⊆ X.PP t Bᶜ) (W : k.Y) (m : W.1 ∈ k.Y0) {ρ : Qb p} {b f : X.Ω}
    (sh : IsSheetOverDisc X t B J W ρ b) (f0 : f ≠ 0) (x : M.A) {η : ℝ} (η0 : 0 < η) (h : ∀ U : k.Y, U.1 ∈ k.Y0 → U.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t W ρ b → U.1.valuation f = 1 → ‖M.e U x‖ ≤ η) : ‖M.e W x‖ ≤ η := by
  have u : ∀ a b : ℂ_[p], ‖a - b‖ ≤ max ‖a‖ ‖b‖ := fun a b => by simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)
  obtain ⟨g, hg, q⟩ := exists_mem_Rb_norm_sub_j_le M x η0
  replace q : ∀ U : k.Y, ‖M.e U x - X.ev U g‖ ≤ η := fun U => by rw [← M.ej g hg, ← map_sub]; exact (norm_e_le_norm _ _ _).trans q
  obtain ⟨C, hC⟩ := hg.2
  obtain ⟨l, hl⟩ := NormedField.exists_lt_norm (Qb p) (C / η)
  obtain ⟨n, hn⟩ := s3_kill hp rc ft sh (f := X.c l) fun U u => c_mem_valuationSubring u.1 l
  have ev : ∀ U ∈ k.Y0, X.c ρ⁻¹ * (t - X.c (X.ev W t)) ∈ U ∧ X.ev U (X.c ρ⁻¹ * (t - X.c (X.ev W t))) = ρ⁻¹ * (X.ev U t - X.ev W t) := fun U u =>
    have a := sub_mem (hY u).2.1 (c_mem_valuationSubring u.1 (X.ev W t))
    ⟨mul_mem (c_mem_valuationSubring u.1 _) a, by rw [place_ev_c_mul u.1 _ a, place_ev_sub u.1 (hY u).2.1 (c_mem_valuationSubring u.1 _), placeValue_const u.1]⟩
  have E1 := eventually_norm_lt_one_of_vanishing_on_fibre k.tr m.1 m.2.1 (f := X.c ρ⁻¹ * (t - X.c (X.ev W t))) fun s hs => by
    rw [map_mul, map_sub, tx s hs, (mem_Fx_insert_Cs_iff.1 hs).2, (mem_Fx_insert_Cs_iff.1 hs).2, (ev W m).2]
    exact ⟨(ev W m).1, by simp⟩
  have on : ∀ U ∈ k.Y0, b ∈ U → ‖X.ev U (b ^ n * g)‖ = ‖X.ev U b‖ ^ n * ‖X.ev U g‖ := fun U u a => by
    rw [place_ev_mul u.1 (pow_mem a n) (hC U (Y0_subset_Y u)).1, place_ev_pow u.1 a, norm_mul, norm_pow]
  have n1 : ∀ a : Qb p, ‖a - 1‖ < 1 → ‖a‖ = 1 := fun a l => by
    have := s3_both (a := 1 - a) (by rwa [norm_sub_rev])
    rwa [sub_sub_cancel_left, norm_neg] at this
  have := norm_eval_le_of_cofinite_bound hp k.tr m.1 m.2.1 (P := fun U => U ∈ k.Y0 ∧ U ∈ X.PP t (Metric.closedBall (X.ev W t) ‖ρ‖))
    (((eventually_places_mem_Y0 k.tr k ⟨0, 1, .inl (by simp)⟩ m m.2.1).and E1).mono fun y e U u => by
      have a := e.1 U u
      have l := (e.2 U u).2
      rw [(ev U a).2, norm_mul, norm_inv, inv_mul_lt_one₀ (norm_pos_iff.2 sh.1)] at l
      exact ⟨a, a.1, (hY a).2.1, mem_closedBall_iff_norm.2 l.le⟩)
    (((ev_holds₂ p X hp).2 _ k.tr).2.2 f f0) (b ^ n * g) ⟨η, η0.le⟩ fun U ⟨a, r⟩ v => by
      obtain ⟨mb, s | s⟩ := (sh.2.2.2.1 _ r.2.2).2.2 U ⟨r.1, r.2.1, rfl⟩ <;> rw [on U a mb]
      · have := hn U r s
        rw [placeValue_const a.1, norm_mul, norm_pow] at this
        rw [div_lt_iff₀ η0] at hl
        exact (mul_le_mul_of_nonneg_left ((hC U (Y0_subset_Y a)).2.trans hl.le) (by positivity)).trans (by rw [← mul_assoc]; exact mul_le_of_le_one_left η0.le this.le)
      · rw [n1 _ s, one_pow, one_mul, ← norm_algebraMap_padicComplex, ← coe_Qb_eq_algebraMap, ← sub_sub_cancel (M.e ⟨U, Y0_subset_Y a⟩ x) (X.ev U g : ℂ_[p])]
        exact (u _ _).trans (max_le (h ⟨U, _⟩ a ⟨r, s⟩ v) (q ⟨U, _⟩))
  rw [on W m ((sh.2.2.2.1 _ sh.2.1.1.2.2).2.2 W ⟨m.1, (hY m).2.1, rfl⟩).1, n1 _ sh.2.1.2, one_pow, one_mul, ← norm_algebraMap_padicComplex, ← coe_Qb_eq_algebraMap] at this
  rw [← sub_add_cancel (M.e W x) (X.ev W g : ℂ_[p])]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (q W) this)
theorem exists_chartRing_quotient_of_norm_le (hρ : IsUnramifiedContinuousRep X t B J fun s => !![1, l s, d s; 0, 1, c s; 0, 0, 1]) (hJt : J ≤ X.PointwiseFixingSubgroup {t}) (hne : PadicSimpsonCocycles.IsNearestPoint t B k a) (hY : k.Y0 ⊆ X.PP t Bᶜ)
    {G : X.Ω} {φ : X.ValuationRings → ℂ_[p]} (G0 : G ≠ 0) (lg : ChartFunctionCondition t B J G) (hG : ∀ V ∈ X.PP t Bᶜ, th X t (fun s => !![1, l s, d s; 0, 1, c s; 0, 0, 1]) V = !![0, (X.ev V G : ℂ_[p]), φ V; 0, 0, 0; 0, 0, 0])
    (hRg : ∀ W w w', IsParameterWithDlog t B W w w' → X.ev W (w' * G) ≠ 0 ∨ (PadicSimpsonCocycles.IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W (w' * G) ∧ ∀ s ∈ J, s • W = W → d s = 0))
    (hz : ∀ V ∈ X.PP t Bᶜ, X.ev V G = 0 → ∀ η > (0 : ℝ), ∃ ρ b, IsSheetOverDisc X t B J V ρ b ∧ ∀ U ∈ X.PP t Bᶜ, U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → ‖φ U‖ * ‖X.ev U t - X.ev V t‖ ≤ η * ‖X.ev U G‖) :
    ∃ g : M.A, ∀ W : k.Y, W.1 ∈ k.Y0 → φ W = X.ev W G * M.e W g := by
  have ⟨ht, _, hJC, _, hmul, hcon, hun⟩ := hρ
  have km := kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0
  have cg := lp_cg padicSimpson_w0
  have hJ := re_le hρ hJt
  have gm := gm_mem_of_rc hρ
  have tn := sub_const_ne_zero_of_transcendental₂ ht
  have tf : ∀ x, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s (t - X.c x) = t - X.c x := fun x s hs => by rw [map_sub, (mem_Fx_insert_Cs_iff.1 hs).1, (mem_Fx_insert_Cs_iff.1 hs).2]
  obtain ⟨Θ, T1, T2, T3⟩ := th_of_w0_re_he_hu_hf padicSimpson_w0 padicSimpson_areEdgeRepresentatives he_holds₂ hu_holds fieldNaturality_holds p X hp k M t B J 3 _ a hρ hJt hY hne.2.1
  obtain ⟨oj, -⟩ := ((padicSimpson_areEdgeRepresentatives p X hp).2.1 t B J 3 _ hρ hJt).2 k M hY ⟨a, hne.2.1⟩
  set f := (t - X.c a) * G with hf
  have f0 : f ≠ 0 := mul_ne_zero (tn a) G0
  have ff : ∀ s ∈ J, s f = f := fun s h => by rw [hf, map_mul, tf a s (hJ h), lg.1 s h]
  have ta : ∀ W ∈ k.Y0, t - X.c a ∈ W ∧ X.ev W (t - X.c a) = X.ev W t - a ∧ X.ev W t - a ≠ 0 := fun W m =>
    ⟨sub_mem (hY m).2.1 (c_mem_valuationSubring m.1 a), by rw [place_ev_sub m.1 (hY m).2.1 (c_mem_valuationSubring m.1 a), placeValue_const m.1], fun e => (hY m).2.2 (sub_eq_zero.1 e ▸ hne.1)⟩
  have ef : ∀ W ∈ k.Y0, X.ev W f = (X.ev W t - a) * X.ev W G := fun W m => by rw [hf, place_ev_mul m.1 (ta W m).1 (lg.2.1 W (hY m)), (ta W m).2.1]
  have P : ∀ W : k.Y, W.1 ∈ k.Y0 → Θ.map (M.e W) = !![0, (X.ev W f : ℂ_[p]), (X.ev W t - a : Qb p) * φ W; 0, 0, 0; 0, 0, 0] := fun W m => by
    rw [T1 W m, ef W m, coe_Qb_mul, hG W (hY m)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have tx : ∀ s ∈ X.PointwiseFixingSubgroup (insert (k.τ 0) X.ConstantField₃), s t = t := fun s hs => by
    obtain ⟨b, e | e⟩ := hne.2.1 <;> rw [e] <;> simp [(mem_Fx_insert_Cs_iff.1 hs).1, (mem_Fx_insert_Cs_iff.1 hs).2]
  have fR : f ∈ k.Rb := by
    refine mem_rb_of_forall_mem ev_holds₂ hp chart_maximumPrinciple_holds (fun V m s hs e => ff s (hun V (hY m) s (mem_Fx_insert_Cs_iff.2 ⟨tx s hs, (mem_Fx_insert_Cs_iff.1 hs).2⟩) e).1) fun V m => ?_
    · by_cases n : V ∈ k.Y0
      · exact mul_mem (ta V n).1 (lg.2.1 V (hY n))
      · obtain ⟨w, w', pm, vw, -⟩ := exists_pm_fixed_parameter ht hne m n
        rw [← V.valuation_le_one_iff, hf, map_mul, ← vw, ← map_mul, V.valuation_le_one_iff]
        exact lg.2.2 V w w' pm
  obtain ⟨β, hΘ⟩ : ∃ β, Θ = !![0, M.j f, β; 0, 0, 0; 0, 0, 0] := by
    refine ⟨Θ 0 2, ?_⟩
    ext i j
    refine eq_of_forall_Y0_e_eq padicSimpson_w0 hp M fun W m => ?_
    have q := congrFun (congrFun (P W m) i) j
    fin_cases i <;> fin_cases j <;> first | rfl | simpa [M.ej _ fR] using q
  subst hΘ
  have eβ : ∀ W : k.Y, W.1 ∈ k.Y0 → M.e W β = (X.ev W t - a : Qb p) * φ W := fun W m => by simpa using congrFun (congrFun (P W m) 0) 2
  have u1 : ∀ W ∈ k.Y0, PadicSimpsonCocycles.IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W (k.τ 0 - X.c (X.ev W (k.τ 0))) := fun W m => by
    have l := valuation_sub_placeValue_lt_one m.1 m.2.1
    refine ⟨fun s h => by rw [map_sub, mem_chartGroup_iff_fixes_coord.1 (oj.1 h).1, (mem_Fx_insert_Cs_iff.1 (hJ h)).2], l, fun w h q => (valuation_le_parameter_of_unramified km cg hp hρ hJt (hY m) h q).trans ?_⟩
    obtain ⟨y, r, hr, e⟩ : ∃ y, ∃ r ∈ W, t - X.c y = r * (k.τ 0 - X.c (X.ev W (k.τ 0))) := by
      obtain ⟨b, e | e⟩ := hne.2.1
      · exact ⟨a + b * X.ev W (k.τ 0), _, c_mem_valuationSubring m.1 b, by rw [map_add, map_mul]; linear_combination e⟩
      · refine ⟨a + b / X.ev W (k.τ 0), _, (div_mem_and_ev_div m.1 (c_mem_valuationSubring m.1 (-b / X.ev W (k.τ 0))) m.2.1 m.2.2.2).1, ?_⟩
        have : X.c (X.ev W (k.τ 0)) ≠ 0 := (map_ne_zero _).2 m.2.2.2
        have : k.τ 0 ≠ 0 := by simpa using sub_const_ne_zero_of_transcendental₂ k.tr 0
        rw [map_add, map_div₀, map_div₀, map_neg, sub_eq_iff_eq_add]
        refine e.trans ?_
        field_simp
        ring
    have q : W.valuation (t - X.c y) ≤ W.valuation (k.τ 0 - X.c (X.ev W (k.τ 0))) := by rw [e, map_mul]; exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 hr)
    rwa [ev_eq_of_valuation_sub_c_lt_one m.1 (q.trans_lt l)]
  have Z : ∀ W : k.Y, X.ev W f = 0 → W.1 ∉ k.Y0 → M.e W β = 0 ∧ PadicSimpsonCocycles.IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W f := fun W e0 m => by
    · obtain ⟨w, w', pm, vw, wn, wl, wf⟩ := exists_pm_fixed_parameter ht hne W.2 m
      obtain ⟨r, rfl, hr⟩ := (km p X hp).1 w
      have vf : W.1.valuation f = W.1.valuation (w' * G) := by rw [hf, map_mul, map_mul, vw]
      obtain ⟨un, cz⟩ := (hRg W _ w' pm).resolve_left (not_not.2 ((ev_eq_zero_iff_valuation_lt_one W.2.1 (lg.2.2 W _ w' pm)).2 (vf ▸ (ev_eq_zero_iff_valuation_lt_one W.2.1 (mem_valuationSubring_of_mem_Rb fR W)).1 e0)))
      obtain ⟨s, h, x, x0, e, hx⟩ := (inertia_km_and_un_at_place km cg hp ht hJ gm W.2.1 wn wl fun s h => wf s (hJ h)).1 r rfl hr
      obtain ⟨N, N0, q⟩ := T3 W r w' pm hr s h x e hx
      have κ0 : N * zC p x * (X.ev W (w' / (t - X.c a)) : ℂ_[p]) ≠ 0 := mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 N0) ((map_ne_zero (algebraMap ℚ_[p] ℂ_[p])).2 (PadicInt.coe_ne_zero.2 x0))) (by
        rw [coe_Qb_eq_algebraMap]; exact (map_ne_zero _).2 ((valuation_eq_one_iff_mem_and_ev_ne_zero W.2.1).1 (by rw [map_div₀, vw, div_self (by simpa using tn a)])).2)
      generalize N * zC p x * (X.ev W (w' / (t - X.c a)) : ℂ_[p]) = κ at q κ0
      rw [← map_pow_of_rc hρ h, cz _ (pow_mem h N) ((MulAction.stabilizer X.Au W.1).pow_mem e N), matrix_exp_of_sq_eq_zero (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three])] at q
      exact ⟨by simpa [κ0] using congrFun (congrFun q 0) 2, un_of_valuation_eq un ff vf⟩
  obtain ⟨K, K0, hK⟩ : ∃ K > (0 : ℝ), ∀ U ∈ k.Y0, ∀ W ∈ k.Y0, K * ‖X.ev U (k.τ 0) - X.ev W (k.τ 0)‖ ≤ ‖X.ev U t - X.ev W t‖ := by
    obtain ⟨b, e⟩ := hne.2.1
    refine ⟨‖b‖, norm_pos_iff.2 (by rintro rfl; exact tn a (by rcases e with e | e <;> simpa [sub_eq_zero] using e)), fun U u W m => ?_⟩
    obtain e | e := e
    · rw [(mem_and_eval_affine_parameter e u.1 u.2.1).2, (mem_and_eval_affine_parameter e m.1 m.2.1).2, add_sub_add_left_eq_sub, ← mul_sub, norm_mul]
    have y : ∀ U ∈ k.Y0, X.ev U t = a + b / X.ev U (k.τ 0) := fun U u => by
      have := div_mem_and_ev_div u.1 (c_mem_valuationSubring u.1 b) u.2.1 u.2.2.2
      rw [congrArg (X.ev U) e, place_ev_add u.1 (c_mem_valuationSubring u.1 a) this.1, this.2, placeValue_const u.1, placeValue_const u.1]
    have u0 : X.ev U (k.τ 0) ≠ 0 := u.2.2.2
    have m0 : X.ev W (k.τ 0) ≠ 0 := m.2.2.2
    rw [← norm_mul, show b * _ = X.ev U (k.τ 0) * (X.ev W (k.τ 0) * (X.ev W t - X.ev U t)) by rw [y U u, y W m]; field_simp; ring, norm_sub_rev]
    exact norm_mul_le_of_le_one_of_le₃ (Y0_subset_Y u).2.2.2.1 (norm_mul_le_of_le_one_of_le₃ (Y0_subset_Y m).2.2.2.1 le_rfl)
  obtain ⟨g, hg⟩ := dvd_twistedInvariant_of_quotientRegularAtZeros hp M fR f0 oj ff (fun W e m => (Z W e m).2) u1 1 (by simp) (by simp) (mul_one 1) (by simp) Set.finite_empty (by simp) β (fun s h => by
      have q := congrFun (congrFun (T2 s h) 0) 2
      simp [Matrix.mul_apply, Fin.sum_univ_three] at q
      exact ⟨M.k (c s), by simp [q]⟩) fun W e => ⟨fun m => (Z W e m).1, fun m b x q => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η η0 => by
      obtain ⟨ρ, b', sh, hK'⟩ := hz W (hY m) ((mul_eq_zero.1 ((ef W m).symm.trans e)).resolve_left (ta W m).2.2) (η * K / (‖x‖ + 1)) (by positivity)
      refine (zero_add η).symm ▸ continuous_sheet_values_firstOrder hp M (rc_trivial_of_rc hρ) hJt tx hY W m sh f0 b η0 fun U u s v => ?_
      have q := congrArg (‖M.e U ·‖) q
      simp only [map_mul, norm_mul, M.ej _ fR, M.ej _ (parameter_sub_const_mem_and_eval hp _).1, (parameter_sub_const_mem_and_eval hp _).2, coe_Qb_eq_algebraMap, norm_algebraMap_padicComplex, eβ U u] at q
      have r := (mul_le_mul_of_nonneg_left (hK U u W m) (norm_nonneg (φ U))).trans (hK' U (hY u) s)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at r
      refine le_of_mul_le_mul_left (q.ge.trans (le_of_mul_le_mul_left ?_ K0)) (norm_pos_iff.2 ((valuation_eq_one_iff_mem_and_ev_ne_zero u.1).1 v).2)
      rw [ef U u, norm_mul]
      calc _ = ‖X.ev U t - a‖ * (‖φ U‖ * (K * ‖X.ev U (k.τ 0) - X.ev W (k.τ 0)‖) * ‖M.e U x‖) := by ring
        _ ≤ ‖X.ev U t - a‖ * (η * K * ‖X.ev U G‖) := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ((norm_e_le_norm M U x).trans (by linarith)) (by positivity)).trans r) (norm_nonneg _)
        _ = _ := by ring)⟩
  refine ⟨g, fun W m => mul_left_cancel₀ (a := ((X.ev W t - a : Qb p) : ℂ_[p])) (by rw [coe_Qb_eq_algebraMap]; exact (map_ne_zero _).2 (ta W m).2.2) ?_⟩
  rw [← eβ W m, hg, map_mul, M.ej _ fR, ef W m, coe_Qb_mul, mul_assoc]
end
theorem firstOrderClass_eq_zero_of_corner_le {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) {G : X.Ω} {l c d : Y.Q → ℂ_[p]} (G0 : G ≠ 0) (lw : A.Lw ⊤ G) (rg : ∀ W, A.IsRegularAtPlace ⊤ G W) (D : IsFirstOrderDeformation₂ 1 l c d)
    (hG : ∀ W, A.bz 1 l W = X.ev W G) (b0 : A.bz 1 c = 0)
    (hz : ∀ V : A.P, X.ev V G = 0 → ∀ η > (0 : ℝ), ∃ ρ b, A.LayerPlaceCondition ⊤ V ρ b ∧ ∀ U, A.IsNearbyPlace V ρ b U → ‖A.co 1 l c d U‖ * ‖localParameterAt₂ V U‖ ≤ η * ‖X.ev U G‖) : c = 0 := by
  have hp := Y.odd
  have ht := A.mp.rc.1
  have hρ := representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_three D) ⊤
  simp only [Cu.co, Pi.one_apply, one_mul, localParameterAt₂, PadicComplex.norm_extends] at hρ hz
  have ft : co_sub A.mp (⊤ : OpenSubgroup Y.Q).toSubgroup ≤ X.PointwiseFixingSubgroup {A.t} := fun s h => A.mp.ft h.1
  have hθ := fun V v => th_upper_unipotent_three fieldNaturality_holds hp (V := V) v hρ
  obtain ⟨φ, hφ⟩ : ∃ φ : X.ValuationRings → ℂ_[p], ∀ V, th X A.t (fun s => !![1, l (A.π s), d (A.π s); 0, 1, c (A.π s); 0, 0, 1]) V 0 2 = φ V := ⟨_, fun _ => rfl⟩
  replace hθ := fun V v => (hθ V v).trans (show _ = !![0, (X.ev V G : ℂ_[p]), φ V; 0, 0, 0; 0, 0, 0] by
    rw [hφ, show cr X A.t 1 (fun s => c (A.π s)) V = 0 from congrFun b0 ⟨V, v⟩, show cr X A.t 1 (fun s => l (A.π s)) V = _ from hG ⟨V, v⟩])
  simp only [hφ] at hz
  obtain ⟨n, k, co, ne⟩ := cn_holds₂ p X hp A.t A.B ht A.mp.rc.2.1 A.mp.ne
  choose a ne using ne
  have M := fun i => (mo_holds₂ p X hp (k i)).some
  choose g hg using fun i => exists_chartRing_quotient_of_norm_le hp (M i) hρ ft (ne i) (co.2.2.2.1 ▸ Set.subset_iUnion (fun i => (k i).Y0) i) G0
    ⟨lw.1, fun V v => lw.2.1 ⟨V, v⟩, fun V w w' h => (lw.2.2 V w w' h).1⟩ hθ (fun W w w' h => (rg W w w' h).imp_right fun ⟨n, u⟩ => ⟨u, fun s a b => by
      rw [show A.π s = 1 from by_contra fun o => n ⟨h.elim (·.1.1) (·.1), s, a.1, b, o⟩, firstOrderCocycle_apply_one D]⟩) fun V v z η y =>
    let ⟨ρ, b, s, q⟩ := hz ⟨V, v⟩ z η y
    ⟨ρ, b, s, fun U u => q ⟨U, u⟩⟩
  obtain ⟨μ, hμ⟩ := exists_const_eq_ev_mul_of_charts hp co M g G0 _ hg
  obtain ⟨y, hy, u⟩ := (A.mp.rc.2.1.eventually_cofinite_notMem.and (((ev_holds₂ p X hp).2 A.t ht).2.2 G G0)).exists
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 A.t ht).2.1 y).1
  have u := (valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (u V v)
  have v : V ∈ X.PP A.t A.Bᶜ := ⟨v.1, v.2.1, (show X.ev V A.t = y from v.2.2) ▸ hy⟩
  funext q
  obtain ⟨s, hs, rfl⟩ := (galoisActionAndLayers_holds p X hp Y.Q A tg).1 q
  have m : s ∈ co_sub A.mp (⊤ : OpenSubgroup Y.Q).toSubgroup := ⟨hs, trivial⟩
  have v' := smul_mem_PP_of_mem_Fx_insert_Cs (re_le hρ ft m) v
  have r := congrFun (congrFun (th_smul_mul_eq_mul_th fieldNaturality_holds hp v hρ m (mem_Fx_singleton_iff.1 (ft m))) 0) 2
  rw [hθ V v, hθ _ v', hμ V v, hμ _ v', (mem_smul_and_ev_smul_eq_of_fixed (re_le hρ ft m) v.1 (lw.1 s m) u.1).2] at r
  have u' : (X.ev V G : ℂ_[p]) ≠ 0 := by rw [coe_Qb_eq_algebraMap]; exact (map_ne_zero _).2 u.2
  generalize (X.ev V G : ℂ_[p]) = e at r u'
  simpa [Matrix.mul_apply, Fin.sum_univ_three, u'] using r
end ProPGrothendieck.HyperbolicCurves
