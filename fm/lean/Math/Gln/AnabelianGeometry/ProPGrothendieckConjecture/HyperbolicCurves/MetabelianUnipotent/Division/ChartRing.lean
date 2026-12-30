import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Division.TwistedInvariants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.RootsOfUnityAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part02

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {X : ClosedCurveField p} {k : AnnulusChart X} (M : CompletedChartRing k) {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {a : Qb p} {ψ c : X.Au → ℂ_[p]}
include hp
theorem continuous_values_on_sheet (rc : IsUnramifiedContinuousRep X t B J (n := 0) 1) (ft : J ≤ X.PointwiseFixingSubgroup {t}) (tx : ∀ s ∈ X.PointwiseFixingSubgroup (insert (k.τ 0) X.ConstantField₃), s t = t) (hY : k.Y0 ⊆ X.PP t Bᶜ) (W : k.Y) (m : W.1 ∈ k.Y0) {ρ : Qb p} {b f : X.Ω}
    (sh : IsSheetOverDisc X t B J W ρ b) (f0 : f ≠ 0) (x : M.A) (K : ℝ) (h : ∀ U : k.Y, U.1 ∈ k.Y0 → U.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t W ρ b → U.1.valuation f = 1 → ‖M.e U x‖ ≤ K * ‖X.ev U (k.τ 0) - X.ev W (k.τ 0)‖) : M.e W x = 0 := by
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η η0 => ?_)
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
  have E2 : ∀ᶠ y in 𝓝 (X.ev W (k.τ 0)), K * ‖y - X.ev W (k.τ 0)‖ < η := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using η0)
  have on : ∀ U ∈ k.Y0, b ∈ U → ‖X.ev U (b ^ n * g)‖ = ‖X.ev U b‖ ^ n * ‖X.ev U g‖ := fun U u a => by
    rw [place_ev_mul u.1 (pow_mem a n) (hC U (Y0_subset_Y u)).1, place_ev_pow u.1 a, norm_mul, norm_pow]
  have n1 : ∀ a : Qb p, ‖a - 1‖ < 1 → ‖a‖ = 1 := fun a l => by
    have := s3_both (a := 1 - a) (by rwa [norm_sub_rev])
    rwa [sub_sub_cancel_left, norm_neg] at this
  have := norm_eval_le_of_cofinite_bound hp k.tr m.1 m.2.1 (P := fun U => U ∈ k.Y0 ∧ U ∈ X.PP t (Metric.closedBall (X.ev W t) ‖ρ‖) ∧ K * ‖X.ev U (k.τ 0) - X.ev W (k.τ 0)‖ < η)
    (((eventually_places_mem_Y0 k.tr k ⟨0, 1, .inl (by simp)⟩ m m.2.1).and (E1.and E2)).mono fun y e U u => by
      have a := e.1 U u
      have l := (e.2.1 U u).2
      rw [(ev U a).2, norm_mul, norm_inv, inv_mul_lt_one₀ (norm_pos_iff.2 sh.1)] at l
      exact ⟨a, ⟨a.1, (hY a).2.1, mem_closedBall_iff_norm.2 l.le⟩, (show X.ev U (k.τ 0) = y from u.2.2) ▸ e.2.2⟩)
    (((ev_holds₂ p X hp).2 _ k.tr).2.2 f f0) (b ^ n * g) ⟨η, η0.le⟩ fun U ⟨a, r, l⟩ v => by
      obtain ⟨mb, s | s⟩ := (sh.2.2.2.1 _ r.2.2).2.2 U ⟨r.1, r.2.1, rfl⟩ <;> rw [on U a mb]
      · have := hn U r s
        rw [placeValue_const a.1, norm_mul, norm_pow] at this
        rw [div_lt_iff₀ η0] at hl
        exact (mul_le_mul_of_nonneg_left ((hC U (Y0_subset_Y a)).2.trans hl.le) (by positivity)).trans (by rw [← mul_assoc]; exact mul_le_of_le_one_left η0.le this.le)
      · rw [n1 _ s, one_pow, one_mul, ← norm_algebraMap_padicComplex, ← coe_Qb_eq_algebraMap, ← sub_sub_cancel (M.e ⟨U, Y0_subset_Y a⟩ x) (X.ev U g : ℂ_[p])]
        exact (u _ _).trans (max_le ((h ⟨U, _⟩ a ⟨r, s⟩ v).trans l.le) (q ⟨U, _⟩))
  rw [on W m ((sh.2.2.2.1 _ sh.2.1.1.2.2).2.2 W ⟨m.1, (hY m).2.1, rfl⟩).1, n1 _ sh.2.1.2, one_pow, one_mul, ← norm_algebraMap_padicComplex, ← coe_Qb_eq_algebraMap] at this
  rw [zero_add, ← sub_add_cancel (M.e W x) (X.ev W g : ℂ_[p])]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (q W) this)
theorem quotient_mem_chartRing (hρ : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, c s; 0, 1]) (hJt : J ≤ X.PointwiseFixingSubgroup {t}) (hne : PadicSimpsonCocycles.IsNearestPoint t B k a) (hY : k.Y0 ⊆ X.PP t Bᶜ) (nr : ∀ s ∈ J, ‖ψ s - 1‖ ≤ ((p : ℝ) ^ 12)⁻¹)
    {G : X.Ω} {z : ℂ_[p]} (G0 : G ≠ 0) (lg : ChartFunctionCondition t B J G) (hG : ∀ V ∈ X.PP t Bᶜ, th X t (fun s => !![ψ s]) V 0 0 = z * X.ev V G)
    (hRg : ∀ W w w', IsParameterWithDlog t B W w w' → X.ev W (w' * G) ≠ 0 ∨ (PadicSimpsonCocycles.IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W (w' * G) ∧ ∀ s ∈ J, s • W = W → c s = 0))
    {J' : Subgroup X.Au} (rc : IsUnramifiedContinuousRep X t B J' (n := 0) 1) (ft : J' ≤ X.PointwiseFixingSubgroup {t})
    (hz : ∀ V ∈ X.PP t Bᶜ, ∃ ρ b, ∃ K : ℝ, IsSheetOverDisc X t B J' V ρ b ∧ ∀ U ∈ X.PP t Bᶜ, U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → ‖cr X t ψ c U‖ ≤ K * ‖X.ev U G‖) :
    ∃ g : M.A, ∀ W : k.Y, W.1 ∈ k.Y0 → cr X t ψ c W = X.ev W G * M.e W g := by
  have ⟨ht, _, hJC, _, hmul, hcon, hun⟩ := hρ
  have km := kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0
  have cg := lp_cg padicSimpson_w0
  have hJ := re_le hρ hJt
  have gm := gm_mem_of_rc hρ
  have tn := sub_const_ne_zero_of_transcendental₂ ht
  have tf : ∀ x, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s (t - X.c x) = t - X.c x := fun x s hs => by rw [map_sub, (mem_Fx_insert_Cs_iff.1 hs).1, (mem_Fx_insert_Cs_iff.1 hs).2]
  obtain ⟨Θ, T1, T2, T3⟩ := th_of_w0_re_he_hu_hf padicSimpson_w0 padicSimpson_areEdgeRepresentatives he_holds₂ hu_holds fieldNaturality_holds p X hp k M t B J 2 _ a hρ hJt hY hne.2.1
  obtain ⟨oj, -⟩ := ((padicSimpson_areEdgeRepresentatives p X hp).2.1 t B J 2 _ hρ hJt).2 k M hY ⟨a, hne.2.1⟩
  set f := (t - X.c a) * G with hf
  have f0 : f ≠ 0 := mul_ne_zero (tn a) G0
  have ff : ∀ s ∈ J, s f = f := fun s h => by rw [hf, map_mul, tf a s (hJ h), lg.1 s h]
  have ta : ∀ W ∈ k.Y0, t - X.c a ∈ W ∧ X.ev W (t - X.c a) = X.ev W t - a ∧ X.ev W t - a ≠ 0 := fun W m =>
    ⟨sub_mem (hY m).2.1 (c_mem_valuationSubring m.1 a), by rw [place_ev_sub m.1 (hY m).2.1 (c_mem_valuationSubring m.1 a), placeValue_const m.1], fun e => (hY m).2.2 (sub_eq_zero.1 e ▸ hne.1)⟩
  have ef : ∀ W ∈ k.Y0, X.ev W f = (X.ev W t - a) * X.ev W G := fun W m => by rw [hf, place_ev_mul m.1 (ta W m).1 (lg.2.1 W (hY m)), (ta W m).2.1]
  have P : ∀ W : k.Y, W.1 ∈ k.Y0 → Θ.map (M.e W) = !![z * (X.ev W f : ℂ_[p]), (X.ev W t - a : Qb p) * cr X t ψ c W; 0, 0] := fun W m => by
    rw [T1 W m, ef W m, coe_Qb_mul, th_affine_eq fieldNaturality_holds hp (hY m) hρ, hG W (hY m)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_left_comm]
  have tx : ∀ s ∈ X.PointwiseFixingSubgroup (insert (k.τ 0) X.ConstantField₃), s t = t := fun s hs => by
    obtain ⟨b, e | e⟩ := hne.2.1 <;> rw [e] <;> simp [(mem_Fx_insert_Cs_iff.1 hs).1, (mem_Fx_insert_Cs_iff.1 hs).2]
  have fR : f ∈ k.Rb := by
    refine mem_rb_of_forall_mem ev_holds₂ hp chart_maximumPrinciple_holds (fun V m s hs e => ff s (hun V (hY m) s (mem_Fx_insert_Cs_iff.2 ⟨tx s hs, (mem_Fx_insert_Cs_iff.1 hs).2⟩) e).1) fun V m => ?_
    · by_cases n : V ∈ k.Y0
      · exact mul_mem (ta V n).1 (lg.2.1 V (hY n))
      · obtain ⟨w, w', pm, vw, -⟩ := exists_pm_fixed_parameter ht hne m n
        rw [← V.valuation_le_one_iff, hf, map_mul, ← vw, ← map_mul, V.valuation_le_one_iff]
        exact lg.2.2 V w w' pm
  obtain ⟨β, hΘ⟩ : ∃ β, Θ = !![M.k z * M.j f, β; 0, 0] := by
    refine ⟨Θ 0 1, ?_⟩
    ext i j
    refine eq_of_forall_Y0_e_eq padicSimpson_w0 hp M fun W m => ?_
    have q := congrFun (congrFun (P W m) i) j
    fin_cases i <;> fin_cases j <;> first | rfl | simpa [M.ej _ fR, M.ek] using q
  subst hΘ
  have eβ : ∀ W : k.Y, W.1 ∈ k.Y0 → M.e W β = (X.ev W t - a : Qb p) * cr X t ψ c W := fun W m => by simpa using congrFun (congrFun (P W m) 0) 1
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
        ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, M.ej _ fR, e0])] at q
      exact ⟨by simpa [κ0] using congrFun (congrFun q 0) 1, un_of_valuation_eq un ff vf⟩
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨d, d', T, dd, nd, fT, hd⟩ := exists_unit_dvd_twisted_smul_sub hp M (rc_character_of_affine hρ) hJt hne hY nr fR f0 (α := M.k z * M.j f) (fun W m => by
    rw [map_mul, M.ek, M.ej _ fR, hG W (hY m), ef W m, coe_Qb_mul]; ring) (dvd_mul_left _ _)
  obtain ⟨g, hg⟩ := dvd_twistedInvariant_of_quotientRegularAtZeros hp M fR f0 oj ff (fun W e m => (Z W e m).2) u1 ψ (fun s h s' h' => (cocycle_of_rc_affine hρ h h').1)
    (fun s h => (nr s h).trans (inv_anti₀ (by positivity) (le_self_pow₀ p1.le (by omega)))) dd nd fT hd β (fun s h => by
      have q := congrFun (congrFun (T2 s h) 0) 1
      simp [Matrix.mul_apply] at q
      exact ⟨M.k z * M.k (c s), by rw [q]; ring⟩) fun W e => ⟨fun m => (Z W e m).1, fun m b x q => by
      obtain ⟨ρ, b', K, sh, hK⟩ := hz W (hY m)
      refine continuous_values_on_sheet hp M rc ft tx hY W m sh f0 b (K * ‖x‖) fun U u s v => ?_
      have q := congrArg (‖M.e U ·‖) q
      simp only [map_mul, norm_mul, M.ej _ fR, M.ej _ (parameter_sub_const_mem_and_eval hp _).1, (parameter_sub_const_mem_and_eval hp _).2, coe_Qb_eq_algebraMap, norm_algebraMap_padicComplex] at q
      have r : ‖M.e U β‖ ≤ K * ‖X.ev U f‖ := by
        rw [eβ U u, ef U u, norm_mul, norm_mul, coe_Qb_eq_algebraMap, norm_algebraMap_padicComplex, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hK U (hY u) s) (norm_nonneg _)
      refine le_of_mul_le_mul_left (q.ge.trans ?_) (norm_pos_iff.2 ((valuation_eq_one_iff_mem_and_ev_ne_zero u.1).1 v).2)
      rw [← mul_assoc, ← mul_assoc, mul_comm _ K]
      exact mul_le_mul_of_nonneg_right (mul_le_mul r (norm_e_le_norm M U x) (norm_nonneg _) ((norm_nonneg _).trans r)) (norm_nonneg _)⟩
  refine ⟨g, fun W m => mul_left_cancel₀ (a := ((X.ev W t - a : Qb p) : ℂ_[p])) (by rw [coe_Qb_eq_algebraMap]; exact (map_ne_zero _).2 (ta W m).2.2) ?_⟩
  rw [← eβ W m, hg, map_mul, M.ej _ fR, ef W m, coe_Qb_mul, mul_assoc]
end
theorem b9_holds : B9 := by
  rintro p _ Y _ _ h x - - X A tg - rfl G ψ c z lw rg z0 zc hG hz
  have hp := Y.odd
  have on := (galoisActionAndLayers_holds p X hp Y.Q A tg).1
  let O : OpenSubgroup Y.Q := ⊤
  obtain ⟨t, B, J, π, mp⟩ := A
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht := mp.rc.1
  have hρ := affine_matrix_cocycle_comp_openSubgroup mp O zc
  obtain ⟨N, hN⟩ : ∃ N : OpenSubgroup Y.Q, ∀ u ∈ N, u ∈ O ∧ ‖ψ u - 1‖ ≤ ((p : ℝ) ^ 12)⁻¹ := by
    have := ((zc.1 1 (one_mem _)).continuousAt O.mem_nhds_one).eventually (Metric.closedBall_mem_nhds (ψ 1) (ε := ((p : ℝ) ^ 12)⁻¹) (by positivity))
    obtain ⟨U, hU, o, m⟩ := mem_nhds_iff.1 (inter_mem O.mem_nhds_one this)
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
    exact ⟨N.toOpenSubgroup, fun u h => ⟨(hU (hN h)).1, by simpa [zc.2.2.1, dist_eq_norm] using (hU (hN h)).2⟩⟩
  have le : co_sub mp N.toSubgroup ≤ co_sub mp O.toSubgroup := fun s h => ⟨h.1, (hN _ h.2).1⟩
  have ft : co_sub mp O.toSubgroup ≤ X.PointwiseFixingSubgroup {t} := fun s h => mp.ft h.1
  have hρ' := rc_of_le_subgroup hρ (co_rc0 mp N) le
  have hθ : ∀ V ∈ X.PP t Bᶜ, th X t (fun s => !![(ψ ∘ π) s]) V 0 0 = z * X.ev V G := fun V v =>
    ((((corner_entry_of_fieldNaturality fieldNaturality_holds p X hp t B _ V v).2 _ _ _).1 hρ hρ).1).symm.trans (hG ⟨V, v⟩)
  have G0 : G ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy⟩ := mp.ne
    obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 y).1
    obtain e | ⟨-, e⟩ := rg V _ _ (.inl ⟨⟨v.1, v.2.1, (show X.ev V t = y from v.2.2) ▸ hy⟩, rfl, rfl⟩)
    · exact e (by rw [mul_zero, place_ev_zero v.1])
    · exact sub_const_ne_zero_of_transcendental₂ ht _ (by simpa using e.2.2 _ (fun s h => by
                                     have := mem_Fx_insert_Cs_iff.1 (re_le hρ ft h)
                                     rw [map_sub, this.1, this.2]) (valuation_sub_placeValue_lt_one v.1 v.2.1))
  obtain ⟨n, k, co, ne⟩ := cn_holds₂ p X hp t B ht mp.rc.2.1 mp.ne
  choose a ne using ne
  have M := fun i => (mo_holds₂ p X hp (k i)).some
  choose g hg using fun i => quotient_mem_chartRing hp (M i) hρ' (le.trans ft) (ne i) (co.2.2.2.1 ▸ Set.subset_iUnion (fun i => (k i).Y0) i) (fun s h => (hN _ h.2).2) G0
    ⟨fun s h => lw.1 s (le h), fun V v => lw.2.1 ⟨V, v⟩, fun V w w' h => (lw.2.2 V w w' h).1⟩ hθ (fun W w w' h => (rg W w w' h).imp_right fun ⟨n, u⟩ => by
      have v : IsPlaceTrivialOnConstants ℚ_[p] W := h.elim (·.1.1) (·.1)
      have e : ∀ s ∈ J, s • W = W → π s = 1 := fun s a b => by_contra fun o => n ⟨v, s, a, b, o⟩
      refine ⟨un_of_unramified_extension hp ht (re_le hρ ft) le (gm_mem_of_rc hρ') v (fun s a b => ⟨a.1, by rw [e s a.1 b]; exact one_mem _⟩) u, fun s a b => ?_⟩
      simpa [e s a.1 b, co_one mp] using congrFun (congrFun hρ.2.2.2.1 0) 1) (co_rc0 mp O) ft fun V v =>
    let ⟨ρ, b, K, s, q⟩ := hz ⟨V, v⟩
    ⟨ρ, b, K, s, fun U u => q ⟨U, u⟩⟩
  obtain ⟨μ, hμ⟩ := exists_const_eq_ev_mul_of_charts hp co M g G0 _ hg
  obtain ⟨y, hy, u⟩ := (mp.rc.2.1.eventually_cofinite_notMem.and (((ev_holds₂ p X hp).2 t ht).2.2 G G0)).exists
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 y).1
  have u := (valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (u V v)
  have v : V ∈ X.PP t Bᶜ := ⟨v.1, v.2.1, (show X.ev V t = y from v.2.2) ▸ hy⟩
  refine ⟨μ / z, fun q hq => ?_⟩
  obtain ⟨s, hs, rfl⟩ := on q
  have m : s ∈ co_sub mp O.toSubgroup := ⟨hs, hq⟩
  have v' := smul_mem_PP_of_mem_Fx_insert_Cs (re_le hρ ft m) v
  have r := congrFun (congrFun (th_smul_mul_eq_mul_th fieldNaturality_holds hp v hρ m (mem_Fx_singleton_iff.1 (ft m))) 0) 1
  rw [th_affine_eq fieldNaturality_holds hp v hρ, th_affine_eq fieldNaturality_holds hp v' hρ, hθ V v, hθ _ v', hμ V v, hμ _ v', (mem_smul_and_ev_smul_eq_of_fixed (re_le hρ ft m) v.1 (lw.1 s m) u.1).2] at r
  have u' : (X.ev V G : ℂ_[p]) ≠ 0 := by rw [coe_Qb_eq_algebraMap]; exact (map_ne_zero _).2 u.2
  generalize (X.ev V G : ℂ_[p]) = e at r u'
  simp [Matrix.mul_apply] at r
  refine mul_left_cancel₀ (mul_ne_zero z0 u') ?_
  field_simp
  refine mul_left_cancel₀ u' ?_
  linear_combination r
end ProPGrothendieck.HyperbolicCurves
