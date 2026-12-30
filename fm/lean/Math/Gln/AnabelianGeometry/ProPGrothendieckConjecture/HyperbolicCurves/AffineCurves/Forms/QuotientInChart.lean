import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.TwistedInvariants

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {X : ClosedCurveField p} {k : AnnulusChart X} (M : CompletedChartRing k) {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {a : Qb p} {ψ c : X.Au → ℂ_[p]}
include hp
theorem exists_unit_dvd_twisted_smul_sub (hρ : IsUnramifiedContinuousRep X t B J fun s => !![ψ s]) (hJ : J ≤ X.PointwiseFixingSubgroup {t}) (hne : PadicSimpsonCocycles.IsNearestPoint t B k a) (y : k.Y0 ⊆ X.PP t Bᶜ) (nr : ∀ s ∈ J, ‖ψ s - 1‖ ≤ ((p : ℝ) ^ 12)⁻¹)
    {f : X.Ω} (fR : f ∈ k.Rb) (f0 : f ≠ 0) {α : M.A} (hα : ∀ W : k.Y, W.1 ∈ k.Y0 → M.e W α = (X.ev W t - a : Qb p) * th X t (fun s => !![ψ s]) W 0 0) (fα : M.j f ∣ α) :
    ∃ (d d' : M.A) (T : Set X.Ω), d * d' = 1 ∧ ‖d - 1‖ ≤ (p : ℝ)⁻¹ ∧ T.Finite ∧ ∀ s : k.G, s.1 ∈ J ⊓ X.PointwiseFixingSubgroup T → M.j f ∣ M.k (ψ s) * s • d - d := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨ha, ⟨b, hb⟩, -⟩ := hne
  obtain ⟨o, co, cn⟩ := ((padicSimpson_areEdgeRepresentatives p X hp).2.1 t B J 1 _ hρ hJ).2 k M y ⟨a, b, hb⟩
  obtain ⟨l, T, -, fT, -, lv, e⟩ := exists_level_fixer_iff_mem_inf M padicSimpson_w0 hp o (Set.empty_subset _) Set.finite_empty
  obtain ⟨d, η, nn, q⟩ := lv.mul tx_holds₂ hp _ ((p : ℝ) ^ 12)⁻¹ (by positivity) (by rw [inv_mul_cancel₀ (by positivity)]) (fun a a' h h' => co a a' ((e _).1 h).1 ((e _).1 h').1)
    (fun ε h => (cn ε h).imp fun U x => ⟨x.1, x.2.1, fun a h h' => x.2.2 a ⟨((e _).1 h).1, h'⟩⟩) fun s h i j => by
      have := nr _ ((e _).1 h).1
      rw [← norm_k_eq M, map_sub, map_one] at this
      fin_cases i; fin_cases j; simpa using this
  have z : (p : ℝ) ^ 6 * ((p : ℝ) ^ 12)⁻¹ ≤ (p : ℝ)⁻¹ := by
    rw [mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity), ← pow_succ']; exact pow_le_pow_right₀ p1.le (by omega)
  have nη : ∀ s : k.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → ∀ i j, ‖(k.κ s : ℚ_[p]) • η i j‖ ≤ (p : ℝ)⁻¹ := fun s h i j => by
    refine (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left (nn i j).2 (norm_nonneg _)).trans (le_trans ?_ z))
    rw [pow_add, mul_assoc, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (lv.kn h)
  obtain ⟨D, hD⟩ := (circle_charts_with_derivation_of_base padicSimpson_w0 p X hp t hρ.1).1
  obtain ⟨R, σ, -, ht, -, -, σ1, -, dR⟩ := exists_rootTower_sign_km_logDeriv k hb
  have tn : t - X.c a ≠ 0 := sub_const_ne_zero_of_transcendental₂ hρ.1 a
  have s1 : D (k.τ 0) / k.τ 0 = X.c σ / (t - X.c a) := by
    have e' : t - X.c a = X.c b * R 0 := by rw [ht]; ring
    have Dc : ∀ a, D (X.c a) = 0 := fun a => D.map_algebraMap a
    have := congrArg D e'
    simp only [map_sub, Derivation.leibniz, Dc, hD, smul_eq_mul] at this
    rw [e'] at tn
    have h1 := left_ne_zero_of_mul tn
    have h2 := right_ne_zero_of_mul tn
    rw [dR, e', map_intCast]; field_simp; linear_combination (exp := 1) -(σ : X.Ω) * this
  have dd : d.1 0 0 * d⁻¹.1 0 0 = 1 := by simpa only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] using congrFun (congrFun d.mul_inv 0) 0
  have hη : η 0 0 = σ * α := eq_of_forall_Y0_e_eq padicSimpson_w0 hp M fun W m => by
    have ev : X.ev W (t - X.c a) = X.ev W t - a := by rw [place_ev_sub m.1 (y m).2.1 (c_mem_valuationSubring m.1 a), placeValue_const m.1]
    have n0 : X.ev W t - a ≠ 0 := fun e => (y m).2.2 (sub_eq_zero.1 e ▸ ha)
    have q' : X.ev W (D (k.τ 0) / k.τ 0) = σ / (X.ev W t - a) := by
      rw [s1, (div_mem_and_ev_div m.1 (c_mem_valuationSubring m.1 _) (sub_mem (y m).2.1 (c_mem_valuationSubring m.1 a)) (ev ▸ n0)).2, placeValue_const m.1, ev]
    rw [map_mul, hα W m, th_eq_of_hg hu_holds hp hρ (y m) (θ := ((X.ev W (D (k.τ 0) / k.τ 0) : Qb p) : ℂ_[p]) • η.map (M.e W)) ⟨k, M, W, T, d, η, D, rfl, m, fT, hD, ⟨a, b, hb⟩,
      ((Matrix.isUnit_iff_isUnit_det _).1 (d.isUnit.map (M.e W).mapMatrix)).ne_zero, by
        ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; ring, fun s hs => ⟨(q s hs).1, nη s hs, (q s hs).2⟩⟩, q', Matrix.smul_apply, smul_eq_mul,
      ← mul_assoc _ _ (η.map _ 0 0), ← coe_Qb_mul, mul_div_cancel₀ _ n0, coe_Qb_eq_algebraMap, map_intCast, map_intCast, ← mul_assoc, ← Int.cast_mul, σ1]
    simp
  refine ⟨_, _, T, dd, by simpa using (nn 0 0).1.trans z, fT, fun s hs => ?_⟩
  have h := (e s).2 hs
  have r := congrFun (congrFun (q s h).2 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_fin_one] at r
  rw [r, ← mul_sub_one]
  refine (dvd_exp_entry_sub_one hp M fR f0 (nη s h) ?_).mul_left _
  rw [hη, padicInt_smul_eq_k_zC_mul]
  exact (fα.mul_left _).mul_left _
theorem exists_chart_quotient_eq_ev_mul (hρ : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, c s; 0, 1]) (hJt : J ≤ X.PointwiseFixingSubgroup {t}) (hne : PadicSimpsonCocycles.IsNearestPoint t B k a) (hY : k.Y0 ⊆ X.PP t Bᶜ) (nr : ∀ s ∈ J, ‖ψ s - 1‖ ≤ ((p : ℝ) ^ 12)⁻¹)
    {G : X.Ω} {z : ℂ_[p]} (G0 : G ≠ 0) (lg : ChartFunctionCondition t B J G) (hG : ∀ V ∈ X.PP t Bᶜ, th X t (fun s => !![ψ s]) V 0 0 = z * X.ev V G)
    (hRg : ∀ W w w', IsParameterWithDlog t B W w w' → X.ev W (w' * G) ≠ 0 ∨ (PadicSimpsonCocycles.IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W (w' * G) ∧ ∀ s ∈ J, s • W = W → c s = 0))
    (hz : ∀ V ∈ X.PP t Bᶜ, X.ev V G = 0 → cr X t ψ c V = 0 ∧ V.valuation G = V.valuation (t - X.c (X.ev V t))) :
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
  have fR : f ∈ k.Rb := by
    refine mem_rb_of_forall_mem ev_holds₂ hp chart_maximumPrinciple_holds (fun V m s hs e => ff s (hun V (hY m) s (mem_Fx_insert_Cs_iff.2 ⟨?_, (mem_Fx_insert_Cs_iff.1 hs).2⟩) e).1) fun V m => ?_
    · obtain ⟨b, e | e⟩ := hne.2.1 <;> rw [e] <;> simp [(mem_Fx_insert_Cs_iff.1 hs).1, (mem_Fx_insert_Cs_iff.1 hs).2]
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
  have Z : ∀ W : k.Y, X.ev W f = 0 → M.e W β = 0 ∧ PadicSimpsonCocycles.IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W f := fun W e0 => by
    by_cases m : W.1 ∈ k.Y0
    · obtain ⟨e, v⟩ := hz W (hY m) ((mul_eq_zero.1 ((ef W m).symm.trans e0)).resolve_left (ta W m).2.2)
      refine ⟨by rw [eβ W m, e, mul_zero], ff, (ev_eq_zero_iff_valuation_lt_one m.1 (mem_valuationSubring_of_mem_Rb fR W)).1 e0, fun w h l => ?_⟩
      rw [hf, map_mul, v, (valuation_eq_one_iff_mem_and_ev_ne_zero m.1).2 ⟨(ta W m).1, (ta W m).2.1 ▸ (ta W m).2.2⟩, one_mul]
      exact valuation_le_parameter_of_unramified km cg hp hρ hJt (hY m) h l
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
  obtain ⟨g, hg⟩ := dvd_of_twisted_invariant_of_vanishing hp M fR f0 oj ff (fun W e => (Z W e).2) ψ (fun s h s' h' => (cocycle_of_rc_affine hρ h h').1)
    (fun s h => (nr s h).trans (inv_anti₀ (by positivity) (le_self_pow₀ p1.le (by omega)))) dd nd fT hd β (fun s h => by
      have q := congrFun (congrFun (T2 s h) 0) 1
      simp [Matrix.mul_apply] at q
      exact ⟨M.k z * M.k (c s), by rw [q]; ring⟩) fun W e => (Z W e).1
  refine ⟨g, fun W m => mul_left_cancel₀ (a := ((X.ev W t - a : Qb p) : ℂ_[p])) (by rw [coe_Qb_eq_algebraMap]; exact (map_ne_zero _).2 (ta W m).2.2) ?_⟩
  rw [← eβ W m, hg, map_mul, M.ej _ fR, ef W m, coe_Qb_mul, mul_assoc]
end
end ProPGrothendieck.HyperbolicCurves
