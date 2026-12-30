import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius

open Complex Matrix MvPowerSeries Filter Topology Finset
noncomputable section
namespace MumfordTateTateForms.LG.Sd
open Raw
abbrev singleExponent (i : ℕ) : Fin 1 →₀ ℕ := Finsupp.single 0 i
theorem singleExponent_apply_zero (d : Fin 1 →₀ ℕ) : singleExponent (d 0) = d := by ext; simp
theorem analyticAt_exists_eq_const_add_coord_mul {G : Pt → ℂ} (a : AnalyticAt ℂ G 0) : ∃ G₁, AnalyticAt ℂ G₁ 0 ∧ ∀ ξ, G ξ = G 0 + ξ 0 * G₁ ξ := by
  have b : AnalyticAt ℂ (fun u : ℂ => G fun _ => u) 0 := a.comp_of_eq (analyticAt_pi_iff.2 fun _ => analyticAt_id) rfl
  obtain ⟨q, hq⟩ := b
  refine ⟨fun ξ => dslope (fun u : ℂ => G fun _ => u) 0 (ξ 0), hq.has_fpower_series_dslope_fslope.analyticAt.comp_of_eq
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (0 : Fin 1)).analyticAt 0) rfl, fun ξ => ?_⟩
  have := sub_smul_dslope (fun u : ℂ => G fun _ => u) 0 (ξ 0)
  rw [sub_zero, smul_eq_mul, show (fun _ => ξ 0) = ξ from funext fun i => congrArg ξ (Subsingleton.elim _ _)] at this
  rw [this]; exact (add_sub_cancel _ _).symm
theorem taylor_series_const_add_mul {h G : Pt → ℂ} (c : ℂ) (a : AnalyticAt ℂ h 0) (b : AnalyticAt ℂ G 0) : tc (fun ξ => c + h ξ * G ξ) = C c + tc h * tc G := by
  rw [← taylorSeries_const₃, ← taylorSeries_mul₄ a b]; exact MvPowerSeries.ext fun d => coeff_taylorSeries_add analyticAt_const (a.mul b) d
theorem taylor_series_comp_truncation {h : Pt → ℂ} (a : AnalyticAt ℂ h 0) (h0 : h 0 = 0) (N : ℕ) : ∀ G : Pt → ℂ, AnalyticAt ℂ G 0 →
    ∃ R, tc (fun ξ => G fun _ => h ξ) = ∑ i ∈ range N, C (coeff (singleExponent i) (tc G)) * tc h ^ i + tc h ^ N * R := by
  induction N with
  | zero => exact fun G _ => ⟨_, by simp; rfl⟩
  | succ N ih =>
    intro G b
    obtain ⟨G₁, c, e⟩ := analyticAt_exists_eq_const_add_coord_mul b
    obtain ⟨R, r⟩ := ih G₁ c
    have e1 : tc G = C (G 0) + X 0 * tc G₁ := by
      rw [← taylorSeries_coord]; exact (congrArg _ (funext e)).trans (taylor_series_const_add_mul _ ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (0 : Fin 1)).analyticAt 0) c)
    have e2 : tc (fun ξ => G fun _ => h ξ) = C (G 0) + tc h * tc fun ξ => G₁ fun _ => h ξ := by
      exact (congrArg _ (funext fun _ => e _)).trans (taylor_series_const_add_mul _ a (c.comp_of_eq (analyticAt_pi_iff.2 fun _ => a) (funext fun _ => h0)))
    have e3 : ∀ i, coeff (singleExponent (i + 1)) (tc G) = coeff (singleExponent i) (tc G₁) := fun i => by
      rw [e1, map_add, coeff_C, if_neg (by simp), zero_add, singleExponent, add_comm, Finsupp.single_add, X_def, coeff_add_monomial_mul, one_mul]
    refine ⟨R, ?_⟩
    rw [e2, r, sum_range_succ', show singleExponent 0 = 0 by simp, taylorCoeff_zero₄, mul_add, mul_sum]
    simp only [e3, pow_succ', mul_left_comm (tc h)]; ring

variable {p : ℕ} [Fact p.Prime]
def IntegralSeriesSubring₂ (p : ℕ) [Fact p.Prime] : Subring (MvPowerSeries (Fin 1) ℂ_[p]) where
  carrier := {f | ∀ d, ‖coeff d f‖ ≤ 1}
  mul_mem' a b d := by
    rw [coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun q _ => (norm_mul _ _).trans_le (mul_le_one₀ (a _) (norm_nonneg _) (b _))
  add_mem' a b d := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a d) (b d))
  neg_mem' a d := by rw [map_neg, norm_neg]; exact a d
  one_mem' d := by rw [coeff_one]; split_ifs <;> simp
  zero_mem' d := by simp
variable {f g H : MvPowerSeries (Fin 1) ℂ_[p]} {s : Fin 1 → ℂ_[p]}
theorem polynomialGrowth_of_integralSeries (a : f ∈ IntegralSeriesSubring₂ p) : HasPolynomialGrowthCoeff f := ⟨1, 0, fun d => by simpa using a d⟩
theorem IS_C {c : ℂ_[p]} (a : ‖c‖ ≤ 1) : C c ∈ IntegralSeriesSubring₂ p := fun d => by rw [coeff_C]; split_ifs <;> simp [a]
theorem IS_div (a : f ∈ IntegralSeriesSubring₂ p) (u : ‖coeff 0 f‖ = 1) (b : g * f ∈ IntegralSeriesSubring₂ p) : g ∈ IntegralSeriesSubring₂ p := fun d => by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    have e := coeff_mul d g f
    rw [← add_sum_erase _ _ (a := (d, 0)) (by simp)] at e
    rw [← mul_one ‖_‖, ← u, ← norm_mul, eq_sub_of_add_eq e.symm, u, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (b d) ?_)
    rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun q m => (norm_mul _ _).trans_le (mul_le_one₀ (ih _ ?_) (norm_nonneg _) (a _))
    obtain ⟨m, m'⟩ := mem_erase.1 m
    rw [HasAntidiagonal.mem_antidiagonal] at m'
    refine lt_of_le_of_ne (m' ▸ le_self_add) fun k => m (Prod.ext k ?_)
    rw [k] at m'; simpa using m'
theorem norm_integral_series_value_lt_one (hs : ∀ i, ‖s i‖ < 1) (a : H ∈ IntegralSeriesSubring₂ p) (z : coeff 0 H = 0) : ‖sm s H‖ < 1 := by
  refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le fun d => ?_) (hs 0)
  by_cases e : d 0 = 0
  · rw [← singleExponent_apply_zero d, e, show singleExponent 0 = 0 by simp, z]; simp
  · rw [norm_mul, Fin.prod_univ_one, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (a d)).trans (pow_le_of_le_one (norm_nonneg _) (hs 0).le e)
theorem integralSeries_sub_constantCoeff (hs : ∀ i, ‖s i‖ < 1) (a : f ∈ IntegralSeriesSubring₂ p) : f - C (coeff 0 f) ∈ IntegralSeriesSubring₂ p ∧ coeff 0 (f - C (coeff 0 f)) = 0 ∧
    sm s (f - C (coeff 0 f)) = sm s f - coeff 0 f := by
  refine ⟨sub_mem a (IS_C (a 0)), by simp, ?_⟩
  rw [sub_eq_add_neg, ← map_neg, sm_add hs (polynomialGrowth_of_integralSeries a) (hasPolynomialGrowthCoeff_C _), sm_const₂, sub_eq_add_neg]
theorem sum_polynomial_in_series (hs : ∀ i, ‖s i‖ < 1) (a : H ∈ IntegralSeriesSubring₂ p) (c : ℕ → ℂ_[p]) (N : ℕ) : sm s (H ^ N) = sm s H ^ N ∧ HasPolynomialGrowthCoeff (∑ i ∈ range N, C (c i) * H ^ i) ∧
    sm s (∑ i ∈ range N, C (c i) * H ^ i) = ∑ i ∈ range N, c i * sm s H ^ i := by
  induction N with
  | zero => exact ⟨by simpa using sm_const₂ s 1, hasPolynomialGrowthCoeff_zero, by simpa using sm_const₂ s 0⟩
  | succ N ih =>
    have b := polynomialGrowth_of_integralSeries (pow_mem a N)
    have e := hasPolynomialGrowthCoeff_mul (hasPolynomialGrowthCoeff_C (c N)) b
    rw [sum_range_succ, sum_range_succ, sm_add hs ih.2.1 e, sm_mul hs (hasPolynomialGrowthCoeff_C _) b, pow_succ, sm_mul hs b (polynomialGrowth_of_integralSeries a), ih.1, ih.2.2, sm_const₂]
    exact ⟨(pow_succ _ _).symm, hasPolynomialGrowthCoeff_add ih.2.1 e, rfl⟩
theorem series_value_substitution (hs : ∀ i, ‖s i‖ < 1) (a : H ∈ IntegralSeriesSubring₂ p) (z : coeff 0 H = 0) (b : HasPolynomialGrowthCoeff f)
    (e : ∀ N, ∃ R, g = ∑ i ∈ range N, C (coeff (singleExponent i) f) * H ^ i + H ^ N * R) : HasPolynomialGrowthCoeff g ∧ sm s g = sm (fun _ => sm s H) f := by
  have su := b.summable (x := fun _ => sm s H) fun _ => norm_integral_series_value_lt_one hs a z
  obtain ⟨B, k, b⟩ := b
  have B0 := growth_const_nonneg_of_coeff_le b
  have dg : ∀ d : Fin 1 →₀ ℕ, d.degree = d 0 := fun d => by rw [Finsupp.degree_eq_sum, Fin.sum_univ_one]
  have xd : X 0 ∣ H := X_dvd_iff.2 fun m h => by rw [← singleExponent_apply_zero m, h, show singleExponent 0 = 0 by simp, z]
  have lo : ∀ N d, d 0 < N → coeff d (g - ∑ i ∈ range N, C (coeff (singleExponent i) f) * H ^ i) = 0 := fun N d h => by
    obtain ⟨R, r⟩ := e N
    rw [r, add_sub_cancel_left]
    exact X_pow_dvd_iff.1 ((pow_dvd_pow_of_dvd xd N).mul_right R) d h
  have bd : ∀ N d, N ≤ d 0 + 1 → ‖coeff d (∑ i ∈ range N, C (coeff (singleExponent i) f) * H ^ i)‖ ≤ B * ((d 0 : ℝ) + 2) ^ k := fun N d h => by
    rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i m => ?_
    rw [coeff_C_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_mem a i d)).trans ((b _).trans ?_)
    have : ((singleExponent i).degree : ℝ) ≤ d 0 := by rw [dg]; have := mem_range.1 m; simp; omega
    gcongr
  have bg : ∀ d, ‖coeff d g‖ ≤ B * ((d 0 : ℝ) + 2) ^ k := fun d => by
    have := lo _ d (Nat.lt_succ_self _)
    rw [map_sub, sub_eq_zero] at this
    exact this ▸ bd _ d le_rfl
  have gg : HasPolynomialGrowthCoeff g := ⟨B, k, fun d => dg d ▸ bg d⟩
  refine ⟨gg, tendsto_nhds_unique (f := fun N => ∑ i ∈ range N, coeff (singleExponent i) f * sm s H ^ i) (l := atTop) ?_ ?_⟩
  · refine Metric.tendsto_atTop.2 fun ε hε => ?_
    have t := (tendsto_add_two_pow_mul_pow_zero k (norm_nonneg _) (hs 0)).const_mul B
    rw [mul_zero] at t
    obtain ⟨N₀, h⟩ := eventually_atTop.1 (t.eventually_le_const (half_pos hε))
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨-, c, d⟩ := sum_polynomial_in_series hs a (fun i => coeff (singleExponent i) f) N
    have := sm_add hs (hasPolynomialGrowthCoeff_add gg (hasPolynomialGrowthCoeff_neg c)) c
    rw [neg_add_cancel_right, d, ← sub_eq_add_neg] at this
    rw [dist_comm, dist_eq_norm, this, add_sub_cancel_right]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le fun d => ?_) (half_lt_self hε)
    rcases lt_or_ge (d 0) N with l | l
    · rw [lo N d l]; simp; positivity
    · refine le_trans ?_ (h (d 0) (hN.trans l))
      rw [norm_mul, Fin.prod_univ_one, norm_pow, ← mul_assoc, map_sub, sub_eq_add_neg]
      exact mul_le_mul_of_nonneg_right ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (bg d) ((norm_neg _).trans_le (bd N d (by omega))))) (by positivity)
  · have := ((Finsupp.single_injective (0 : Fin 1)).hasSum_iff fun d h => (h ⟨_, singleExponent_apply_zero d⟩).elim).2 su.hasSum
    simpa [sm] using this.tendsto_sum_nat

theorem levelThree_isFamily : Φ₃.Fam 3 := sigma_fibre _ 3 (by norm_num) (by decide) (thetaFamily_raw_moving (by norm_num))
variable {j : ℂ →+* ℂ_[p]} {τ : Pt} {F G : Fn 1} {x : Fin 1 → ℂ_[p]}
theorem constantCoeff_map_levelThree_series (h : τ ∈ Φ₃.T) (F : Fn 1) : coeff 0 ((Φ₃.ser τ F).map j) = j (F τ) := by
  rw [coeff_map, ser, taylorCoeff_zero₄, Function.comp, (levelThree_isFamily.chart.2 τ h).2.1]
theorem IsIntegralAt₃.levelThree_admissible_of_integral (a : IsIntegralAt₃ j τ F) : F ∈ Φ₃.SlowGrowthSubring j τ := mem_admissible_iff.2 ⟨a.1, polynomialGrowth_of_integralSeries a.2⟩
theorem IsIntegralAt₃.msNear (a : IsIntegralAt₃ j τ F) (h : τ ∈ Φ₃.T) (n : Φ₃.Near j τ x) : ‖Φ₃.val j τ x F - j (F τ)‖ < 1 := by
  obtain ⟨b, c, d⟩ := integralSeries_sub_constantCoeff (f := (Φ₃.ser τ F).map j) n a.2
  rw [← constantCoeff_map_levelThree_series h, val_eq, ← d]; exact norm_integral_series_value_lt_one n b c
theorem exists_local_left_inverse_legendre_parameter (h : τ ∈ Φ₃.T) : ∃ r : ℂ → ℂ, ∀ᶠ y in 𝓝 τ, r (thT (y 0)) = y 0 := by
  have a : AnalyticAt ℂ thT (τ 0) := function_is_analytic (fun _ h => (hasDerivAt_theta_parameter h).1) h
  have b : deriv thT (τ 0) ≠ 0 := by
    have := (th_sig h).ne
    rw [(hasDerivAt_theta_parameter h).1.deriv]
    simp [this.1, sub_ne_zero.2 this.2, thetaPeriod_ne_zero h]
  exact ⟨_, (continuous_apply 0).continuousAt.eventually (a.hasStrictDerivAt.eventually_left_inverse b)⟩
theorem legendre_integral_series_statement_holds : ChStmt := fun p _ j φ x x' τ h h' an it n e => by
  obtain ⟨b, c, d⟩ := integralSeries_sub_constantCoeff (f := (Φ₃.ser τ fun y => thT (φ y 0)).map j) n it.2
  rw [constantCoeff_map_levelThree_series h] at b c d
  rw [← val_eq, ← e] at d
  obtain ⟨s1, s2, -⟩ := levelThree_isFamily.chart.2 τ h
  obtain ⟨t1, t2, t3⟩ := levelThree_isFamily.chart.2 _ h'
  refine ⟨fun i => by rw [Subsingleton.elim i 0]; exact (congrArg norm d).symm.trans_lt (norm_integral_series_value_lt_one n b c), fun F m => ?_⟩
  obtain ⟨m, m'⟩ := mem_admissible_iff.1 m
  let u : Pt → ℂ := fun ξ => thT (φ (Φ₃.sec τ ξ) 0) - thT (φ τ 0)
  have ua : AnalyticAt ℂ u 0 := AnalyticAt.sub it.1 analyticAt_const
  have u0 : u 0 = 0 := by simp only [u, s2, sub_self]
  have uv : AnalyticAt ℂ (fun ξ (_ : Fin 1) => u ξ) 0 := analyticAt_pi_iff.2 fun _ => ua
  have ut : Tendsto (fun ξ (_ : Fin 1) => u ξ) (𝓝 0) (𝓝 0) := uv.continuousAt.tendsto.trans (by rw [u0]; rfl)
  obtain ⟨r, hr⟩ := exists_local_left_inverse_legendre_parameter h'
  have ev : (F ∘ φ) ∘ Φ₃.sec τ =ᶠ[𝓝 0] fun ξ => (F ∘ Φ₃.sec (φ τ)) fun _ => u ξ := by
    have a1 : Tendsto (fun ξ => φ (Φ₃.sec τ ξ)) (𝓝 0) (𝓝 (φ τ)) := an.continuousAt.tendsto.comp (s1.continuousAt.tendsto.trans (by rw [s2]))
    have a2 := t1.continuousAt.tendsto.comp ut
    rw [t2] at a2
    filter_upwards [a1.eventually hr, a2.eventually hr, ut.eventually t3] with ξ q1 q2 q3
    refine congrArg F (funext fun i => ?_)
    rw [Subsingleton.elim i 0, ← q1]
    exact (congrArg r ((congrFun q3 0).trans (add_sub_cancel _ _)).symm).trans q2
  have tu : (tc u).map j = (Φ₃.ser τ fun y => thT (φ y 0)).map j - C (j (thT (φ τ 0))) := by
    rw [← map_C, ← map_sub, ← taylorSeries_const₃]; exact congrArg _ (taylorSeries_sub it.1 analyticAt_const)
  obtain ⟨k, k'⟩ := series_value_substitution (g := (Φ₃.ser τ (F ∘ φ)).map j) n b c m' fun N => by
    obtain ⟨R, r⟩ := taylor_series_comp_truncation ua u0 N _ m
    exact ⟨R.map j, by rw [ser, taylorSeries_congr₂ ev, r, ← tu]; simp [ser]⟩
  refine ⟨mem_admissible_iff.2 ⟨(AnalyticAt.comp_of_eq m uv (funext fun _ => u0)).congr ev.symm, k⟩, k'.trans ?_⟩
  rw [d, val_eq]; congr 1; funext i; rw [Subsingleton.elim i 0]; rfl

end MumfordTateTateForms.LG.Sd
