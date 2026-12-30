import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.PrincipalIdeals

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal FormalMultilinearSeries
open scoped Topology
section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {φ ψ : ℕ → K} {R : ℝ} {z t : K}
def hnS (φ : ℕ → K) (z : K) : K := ∑' k, φ k * z ^ k
def hnT (φ : ℕ → K) (k : ℕ) : K := k * φ k
def hnB (φ : ℕ → K) (R : ℝ) : Prop := φ 0 = 0 ∧ ∀ k, ‖φ k‖ * R ^ k ≤ 1
theorem hasFPowerSeriesOnBall_seriesSum_ofScalars (R0 : 0 < R) (h : hnB φ R) : HasFPowerSeriesOnBall (hnS φ) (ofScalars K φ) 0 (ENNReal.ofReal R) := by
  have l : ENNReal.ofReal R ≤ (ofScalars K φ).radius := le_radius_of_bound _ 1 (r := R.toNNReal) fun n => by
    rw [ofScalars_norm, Real.coe_toNNReal _ R0.le]; exact h.2 n
  have p0 := ENNReal.ofReal_pos.2 R0
  have e : hnS φ = (ofScalars K φ).sum := (ofScalarsSum_eq_tsum φ).symm
  rw [e]; exact (FormalMultilinearSeries.hasFPowerSeriesOnBall _ (p0.trans_le l)).mono p0 l
omit [CompleteSpace K] in
theorem hn_mem (n : ‖z‖ < R) : z ∈ Metric.eball (0 : K) (ENNReal.ofReal R) := by
  rw [Metric.eball_ofReal]; simpa using n
theorem hasSum_coeff_mul_pow_seriesSum (h : hnB φ R) (n : ‖z‖ < R) : HasSum (fun k => φ k * z ^ k) (hnS φ z) := by
  have := (hasFPowerSeriesOnBall_seriesSum_ofScalars ((norm_nonneg z).trans_lt n) h).hasSum (hn_mem n)
  rwa [ofScalars_apply_eq', zero_add] at this
theorem analyticAt_hnS (h : hnB φ R) (n : ‖z‖ < R) : AnalyticAt K (hnS φ) z := (hasFPowerSeriesOnBall_seriesSum_ofScalars ((norm_nonneg z).trans_lt n) h).analyticAt_of_mem (hn_mem n)
theorem seriesSum_euler_eq_mul_deriv (h : hnB φ R) (n : ‖z‖ < R) : hnS (hnT φ) z = z * deriv (hnS φ) z := by
  have := ((hasFPowerSeriesOnBall_seriesSum_ofScalars ((norm_nonneg z).trans_lt n) h).fderiv.hasSum (hn_mem n)).mapL (ContinuousLinearMap.apply K K z)
  simp only [ContinuousLinearMap.apply_apply, derivSeries_apply_diag, ofScalars_apply_eq, zero_add, fderiv_eq_smul_deriv, smul_eq_mul] at this
  refine HasSum.tsum_eq ((hasSum_nat_add_iff' 1).1 ?_)
  simpa [hnT, mul_assoc] using this
theorem deriv_seriesSum_zero_eq_coeff_one (R0 : 0 < R) (h : hnB φ R) : deriv (hnS φ) 0 = φ 1 := by
  rw [(hasFPowerSeriesOnBall_seriesSum_ofScalars R0 h).hasFPowerSeriesAt.deriv, ofScalars_apply_eq]; simp
omit [CompleteSpace K] in
theorem eulerCoeff_add_smul (t : K) : hnT (φ + t • ψ) = hnT φ + t • hnT ψ := by
  ext k; simp [hnT]; ring
theorem seriesSum_add_smul (h : hnB φ R) (g : hnB ψ R) (n : ‖z‖ < R) (t : K) : hnS (φ + t • ψ) z = hnS φ z + t * hnS ψ z := by
  refine HasSum.tsum_eq ?_
  simpa [add_mul, mul_assoc] using (hasSum_coeff_mul_pow_seriesSum h n).add ((hasSum_coeff_mul_pow_seriesSum g n).mul_left t)
theorem eventually_exists_zero_add_mul_of_deriv_ne_zero {F G : K → K} (hF : AnalyticAt K F z) (hG : AnalyticAt K G z) (d : deriv F z ≠ 0) (f : F z = 0) {P : K × K → Prop} (h : ∀ᶠ x in 𝓝 (z, (0 : K)), P x) :
    ∀ᶠ t in 𝓝 0, ∃ y, F y + t * G y = 0 ∧ P (y, t) := by
  have a := HasStrictFDerivAt.comp (f := Prod.fst) (z, (0 : K)) hF.hasStrictDerivAt.hasStrictFDerivAt hasStrictFDerivAt_fst
  have b := HasStrictFDerivAt.comp (f := Prod.fst) (z, (0 : K)) hG.hasStrictDerivAt.hasStrictFDerivAt hasStrictFDerivAt_fst
  have c := ((a.add (hasStrictFDerivAt_snd.mul b)).prodMk hasStrictFDerivAt_snd).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 fun x => ⟨((x.1 - x.2 * G z) / deriv F z, x.2), by ext <;> simp; field_simp; ring⟩)
  have e : ∀ᶠ x in 𝓝 ((0 : K), (0 : K)), ∃ y, F y + x.2 * G y = x.1 ∧ P (y, x.2) := by
    have : ∀ᶠ x in map (fun x : K × K => (F x.1 + x.2 * G x.1, x.2)) (𝓝 (z, 0)), ∃ y, F y + x.2 * G y = x.1 ∧ P (y, x.2) :=
      eventually_map.2 (h.mono fun x hx => ⟨x.1, rfl, hx⟩)
    have c' : map (fun x : K × K => (F x.1 + x.2 * G x.1, x.2)) (𝓝 (z, 0)) = 𝓝 (F z + 0 * G z, 0) := c
    rwa [c', f, zero_mul, add_zero] at this
  exact ((Continuous.prodMk_right (0 : K)).tendsto (0 : K)).eventually e
variable [IsUltrametricDist K]
omit [CompleteSpace K] in
theorem hnB_hnT (R0 : 0 < R) (h : hnB φ R) : hnB (hnT φ) R := ⟨by simp [hnT], fun k => by
  rw [hnT, norm_mul, mul_assoc]
  exact mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one K k) (by positivity) (h.2 k)⟩
omit [CompleteSpace K] in
theorem hnB_add_smul (R0 : 0 < R) (h : hnB φ R) (g : hnB ψ R) (n : ‖t‖ ≤ 1) : hnB (φ + t • ψ) R := ⟨by simp [h.1, g.1], fun k => by
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max (φ k) (t * ψ k)) (by positivity)).trans ?_
  rw [max_mul_of_nonneg _ _ (by positivity), norm_mul, mul_assoc]
  exact max_le (h.2 k) (mul_le_one₀ n (by positivity) (g.2 k))⟩
theorem norm_hnS_sub_linear_le (h : hnB φ R) (n : ‖z‖ < R) : ‖hnS φ z - φ 1 * z‖ ≤ (‖z‖ * R⁻¹) ^ 2 := by
  have R0 := (norm_nonneg z).trans_lt n
  have e := ((hasSum_nat_add_iff' (f := fun k => φ k * z ^ k) 2).2 (hasSum_coeff_mul_pow_seriesSum h n)).tsum_eq
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, h.1, zero_mul, zero_add, pow_one] at e
  rw [← e]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k => ?_
  have l : ‖z‖ * R⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one R0).2 n.le
  calc ‖φ (k + 2) * z ^ (k + 2)‖ = ‖φ (k + 2)‖ * R ^ (k + 2) * (‖z‖ * R⁻¹) ^ (k + 2) := by rw [norm_mul, norm_pow, mul_assoc, ← mul_pow, mul_left_comm R, mul_inv_cancel₀ R0.ne', mul_one]
    _ ≤ (‖z‖ * R⁻¹) ^ (k + 2) := mul_le_of_le_one_left (by positivity) (h.2 _)
    _ ≤ _ := pow_le_pow_of_le_one (by positivity) l (by omega)
theorem localField_key (h : hnB φ R) (g : hnB ψ R) (n : ‖z‖ < R) (c : K) (f : hnS (hnT φ) z = 0) (d : deriv (hnS (hnT φ)) z ≠ 0) {P : K × K → Prop} (hP : ∀ᶠ x in 𝓝 (z, (0 : K)), P x) :
    ∀ᶠ t in 𝓝 (0 : K), ∃ y, ‖y‖ < R ∧ t * c + hnS (hnT (φ + t • ψ)) y = 0 ∧ (y ≠ 0 → hnS (hnT (hnT (φ + t • ψ))) y ≠ 0) ∧ P (y, t) := by
  have R0 := (norm_nonneg z).trans_lt n
  have h1 := hnB_hnT R0 h
  have g1 := hnB_hnT R0 g
  have a : ContinuousAt (fun x : K × K => deriv (hnS (hnT φ)) x.1 + x.2 * deriv (hnS (hnT ψ)) x.1) (z, 0) := by
    have u := ContinuousAt.comp (f := Prod.fst) (x := (z, (0 : K))) (analyticAt_hnS h1 n).deriv.continuousAt continuousAt_fst
    have v := ContinuousAt.comp (f := Prod.fst) (x := (z, (0 : K))) (analyticAt_hnS g1 n).deriv.continuousAt continuousAt_fst
    have := u.add (continuousAt_snd.mul v)
    exact this
  have b : ∀ᶠ x in 𝓝 (z, (0 : K)), ‖x.1‖ < R := (continuous_fst.norm.tendsto (z, (0 : K))).eventually_lt_const n
  refine (eventually_exists_zero_add_mul_of_deriv_ne_zero (G := fun y => c + hnS (hnT ψ) y) (analyticAt_hnS h1 n) (analyticAt_const.add (analyticAt_hnS g1 n)) d f
    (b.and ((a.eventually_ne (y := 0) (by simpa using d)).and hP))).mono fun t ⟨y, e, n', d', q⟩ => ⟨y, n', ?_, fun y0 => ?_, q⟩
  · rw [eulerCoeff_add_smul, seriesSum_add_smul h1 g1 n', ← e]; ring
  · rw [eulerCoeff_add_smul, eulerCoeff_add_smul, seriesSum_add_smul (hnB_hnT R0 h1) (hnB_hnT R0 g1) n', seriesSum_euler_eq_mul_deriv h1 n', seriesSum_euler_eq_mul_deriv g1 n', mul_left_comm, ← mul_add]
    exact mul_ne_zero y0 d'
theorem exists_simple_zero_perturbed_quadratic_bound {ρ : ℝ} (r0 : 0 < ρ) (R0 : 0 < R) (h : hnB φ R) (g : hnB ψ R) {c : K} (c1 : ‖c‖ = 1) (d : φ 1 ≠ 0) : ∃ M : ℝ, ∀ᶠ t in 𝓝 (0 : K), t ≠ 0 → ∃ z, ‖z‖ ≤ ρ ∧
    (z ≠ 0 ∧ t * c + hnS (hnT (φ + t • ψ)) z = 0 ∧ hnS (hnT (hnT (φ + t • ψ))) z ≠ 0) ∧ ‖z * φ 1 + t * c‖ ≤ M * ‖t‖ ^ 2 ∧ ‖hnS (φ + t • ψ) z + t * c‖ ≤ M * ‖t‖ ^ 2 := by
  have n : ‖(0 : K)‖ < R := by simpa using R0
  have d0 := norm_pos_iff.2 d
  have s0 := inv_pos.2 R0
  have z0 {χ : ℕ → K} (h : hnB χ R) : hnS χ 0 = 0 := by simpa using norm_hnS_sub_linear_le h n
  have p1 : ∀ᶠ x : K × K in 𝓝 (0, 0), ‖x.1‖ < ρ := (continuous_fst.norm.tendsto _).eventually_lt_const (by simpa using r0)
  have p2 : ∀ᶠ x : K × K in 𝓝 (0, 0), ‖x.2‖ < 1 := (continuous_snd.norm.tendsto _).eventually_lt_const (by simp)
  have p3 : ∀ᶠ x : K × K in 𝓝 (0, 0), ‖x.1‖ * R⁻¹ ^ 2 + ‖x.2‖ * R⁻¹ < ‖φ 1‖ / 2 :=
    (Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa using d)
  refine ⟨2 * (2 / ‖φ 1‖ * R⁻¹) ^ 2 + 2 / ‖φ 1‖ * R⁻¹, (localField_key h g n c (z0 (hnB_hnT R0 h)) (by rw [deriv_seriesSum_zero_eq_coeff_one R0 (hnB_hnT R0 h)]; simpa [hnT] using d)
    (p1.and (p2.and p3))).mono fun t ⟨y, n', e, s, q1, q2, q3⟩ t0 => ?_⟩
  have b := hnB_add_smul R0 h g q2.le
  have y0 : y ≠ 0 := by
    rintro rfl
    rw [z0 (hnB_hnT R0 b), add_zero] at e
    exact mul_ne_zero t0 (norm_pos_iff.1 (c1 ▸ one_pos)) e
  have e1 := norm_hnS_sub_linear_le b n'
  have e2 := norm_hnS_sub_linear_le (hnB_hnT R0 b) n'
  rw [eq_neg_of_add_eq_zero_right e, show hnT (φ + t • ψ) 1 = φ 1 + t * ψ 1 by simp [hnT]] at e2
  rw [show (φ + t • ψ) 1 = φ 1 + t * ψ 1 from rfl] at e1
  have g1 : ‖ψ 1‖ ≤ R⁻¹ := by rw [← one_div, le_div_iff₀ R0]; simpa using g.2 1
  have k1 : ‖y * φ 1 + t * c‖ ≤ (‖y‖ * R⁻¹) ^ 2 + ‖t‖ * (‖y‖ * R⁻¹) := by
    rw [← norm_neg, show -(y * φ 1 + t * c) = -(t * c) - (φ 1 + t * ψ 1) * y + t * (y * ψ 1) by ring]
    refine (norm_add_le _ _).trans (add_le_add e2 ?_)
    rw [norm_mul, norm_mul]; gcongr
  have k2 : ‖hnS (φ + t • ψ) y + t * c‖ ≤ (‖y‖ * R⁻¹) ^ 2 + (‖y‖ * R⁻¹) ^ 2 := by
    refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add e1 e2))
    congr 1; ring
  have k3 : ‖y‖ ≤ 2 / ‖φ 1‖ * ‖t‖ := by
    have := norm_sub_le (y * φ 1 + t * c) (t * c)
    rw [add_sub_cancel_right, norm_mul, norm_mul, c1] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ d0]
    nlinarith [mul_le_mul_of_nonneg_left q3.le (norm_nonneg y)]
  have k4 : ‖y‖ * R⁻¹ ≤ 2 / ‖φ 1‖ * R⁻¹ * ‖t‖ := by nlinarith
  have k5 := pow_le_pow_left₀ (by positivity) k4 2
  have k6 := mul_le_mul_of_nonneg_left k4 (norm_nonneg t)
  have k7 : 0 ≤ ‖t‖ * (‖y‖ * R⁻¹) := by positivity
  exact ⟨y, q1.le, ⟨y0, e, s y0⟩, by nlinarith [sq_nonneg (‖y‖ * R⁻¹)], by nlinarith⟩
end
section
variable {p : ℕ} [Fact p.Prime]
theorem norm_padicIntCast_complex_eq (a : ℤ_[p]) : ‖zC p a‖ = ‖a‖ := padicComplex_norm_algebraMap (a : ℚ_[p])
theorem tendsto_zC_zero : Tendsto (zC p) (𝓝 0) (𝓝 0) := by
  have := (AddMonoidHomClass.isometry_of_norm (zC p) norm_padicIntCast_complex_eq).continuous.tendsto 0
  rwa [map_zero] at this
theorem seriesSum_galoisExtendCompletion {φ : ℕ → ℂ_[p]} {R : ℝ} {z : ℂ_[p]} (h : hnB φ R) (n : ‖z‖ < R) {σ : padicAbsGaloisGroup p} (f : ∀ k, galoisExtendCompletion σ (φ k) = φ k) :
    hnS φ (galoisExtendCompletion σ z) = galoisExtendCompletion σ (hnS φ z) := by
  refine HasSum.tsum_eq ?_
  simpa [Function.comp_def, f] using (hasSum_coeff_mul_pow_seriesSum h n).map (galoisExtendCompletion σ) (galoisExtendCompletion_continuous σ)
theorem exists_relIndex_ne_zero_dist_galoisExtendCompletion_lt (x : ℂ_[p]) {δ : ℝ} (d : 0 < δ) (Γ : Subgroup (padicAbsGaloisGroup p)) : ∃ U : Subgroup (padicAbsGaloisGroup p), U.relIndex Γ ≠ 0 ∧ ∀ σ ∈ U, dist (galoisExtendCompletion σ x) x < δ := by
  have m (σ τ : padicAbsGaloisGroup p) : galoisExtendCompletion (σ * τ) x = galoisExtendCompletion σ (galoisExtendCompletion τ x) := instMulSemiringActionAbsGaloisPadicComplex.mul_smul σ τ x
  have o : galoisExtendCompletion 1 x = x := instMulSemiringActionAbsGaloisPadicComplex.one_smul x
  have i (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : dist (galoisExtendCompletion σ a) (galoisExtendCompletion σ b) = dist a b := dist_padicAbsGalois_smul σ a b
  let U : Subgroup (padicAbsGaloisGroup p) :=
    { carrier := {σ | dist (galoisExtendCompletion σ x) x < δ}
      mul_mem' := fun {σ τ} a b => (IsUltrametricDist.dist_triangle_max _ (galoisExtendCompletion σ x) _).trans_lt (max_lt (by rw [m, i]; exact b) a)
      one_mem' := by show dist _ _ < δ; rwa [o, dist_self]
      inv_mem' := fun {σ} a => by show dist _ _ < δ; rw [← i σ, ← m, mul_inv_cancel, o, dist_comm]; exact a }
  have := Subgroup.quotient_finite_of_isOpen U (isOpen_lt ((continuous_padicAbsGalois_orbit x).dist continuous_const) continuous_const)
  refine ⟨U, fun h => ?_, fun _ h => h⟩
  have := Subgroup.relIndex_eq_zero_of_le_right le_top h
  rw [Subgroup.relIndex_top_right] at this
  exact Subgroup.index_ne_zero_of_finite this
end
theorem henselSimpleZeros_holds : HenselSimpleZeros := by
  intro p _ _ φ ψ ρ r0 h g
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have l : ρ < p * ρ := lt_mul_of_one_lt_left r0 p1
  have R0 := r0.trans l
  replace h : hnB φ (p * ρ) := h
  replace g : hnB ψ (p * ρ) := g
  have h1 := hnB_hnT R0 h
  have dr {z r} (n : ‖z‖ ≤ ρ) (s : IsSimpleZeroOfDlogForm r φ z) : deriv (hnS (hnT φ)) z ≠ 0 := right_ne_zero_of_mul ((seriesSum_euler_eq_mul_deriv h1 (n.trans_lt l)).symm.trans_ne s.2.2)
  refine ⟨fun z n s => ?_, fun c d => ?_, fun r z w n s hw Γ hΓ => ?_⟩
  · have b : ∀ᶠ x : ℂ_[p] × ℂ_[p] in 𝓝 (z, 0), ‖x.1 - z‖ < ‖z‖ :=
      ((continuous_fst.sub continuous_const).norm.tendsto _).eventually_lt_const (by simpa using s.1)
    refine (tendsto_zC_zero.eventually (localField_key h g (n.trans_lt l) 0 (by have := s.2.1; rwa [map_zero, zero_add] at this) (dr n s) b)).mono fun a ⟨y, _, e, t, q⟩ => ?_
    have k : ‖y‖ = ‖z‖ := by
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm q.ne
      rwa [sub_add_cancel, max_eq_right q.le] at this
    have y0 : y ≠ 0 := norm_pos_iff.1 (k ▸ norm_pos_iff.2 s.1)
    exact ⟨y, k, y0, by rw [mul_zero] at e; rw [map_zero]; exact e, t y0⟩
  · obtain ⟨M, hM⟩ := exists_simple_zero_perturbed_quadratic_bound r0 R0 h g ((norm_padicIntCast_complex_eq c.1).trans (PadicInt.norm_units c)) d
    refine ⟨M, eventually_nhdsWithin_iff.2 ((tendsto_zC_zero.eventually hM).mono fun a k a0 => ?_)⟩
    have := k (norm_pos_iff.1 (by rw [norm_padicIntCast_complex_eq]; exact norm_pos_iff.2 a0))
    rw [norm_padicIntCast_complex_eq, ← map_mul] at this
    exact this
  · have n' := n.trans_lt l
    obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      ((analyticAt_hnS h1 n').differentiableAt.hasDerivAt.eventually_ne (c := hnS (hnT φ) z) (dr n s)))
    have w0 : w ≠ 0 := by rintro rfl; exact s.2.2 (by rw [← hw]; simp)
    obtain ⟨U, u1, u2⟩ := exists_relIndex_ne_zero_dist_galoisExtendCompletion_lt z d0 Γ
    obtain ⟨V, v1, v2⟩ := exists_relIndex_ne_zero_dist_galoisExtendCompletion_lt w (dist_pos.2 (neg_ne_self.2 w0)) Γ
    intro k
    refine Subgroup.relIndex_inf_ne_zero u1 v1 ?_
    rw [← Subgroup.inf_relIndex_right]
    refine Subgroup.relIndex_eq_zero_of_le_left (fun σ ⟨⟨a, b⟩, c⟩ => ?_) k
    have f0 : ∀ k, galoisExtendCompletion σ (φ k) = φ k := hΓ σ c
    have f1 : ∀ k, galoisExtendCompletion σ (hnT φ k) = hnT φ k := fun k => by rw [hnT, map_mul, map_natCast, f0]
    have f2 : ∀ k, galoisExtendCompletion σ (hnT (hnT φ) k) = hnT (hnT φ) k := fun k => by rw [hnT, map_mul, map_natCast, f1]
    have e : hnS (hnT φ) z = -zC p r := eq_neg_of_add_eq_zero_right s.2.1
    have z1 : galoisExtendCompletion σ z = z := by
      by_contra ne
      refine hδ (u2 σ a) ne ?_
      rw [seriesSum_galoisExtendCompletion h1 n' f1, e, map_neg]
      exact congrArg _ (padicAbsGalois_smul_algebraMap σ (r : ℚ_[p]))
    have w2 : galoisExtendCompletion σ w ^ 2 = w ^ 2 := by
      rw [← map_pow, hw]
      exact (seriesSum_galoisExtendCompletion (hnB_hnT R0 h1) n' f2).symm.trans (congrArg _ z1)
    have w1 : galoisExtendCompletion σ w = w := (sq_eq_sq_iff_eq_or_eq_neg.1 w2).resolve_right fun q => (v2 σ b).ne (by rw [q])
    exact Prod.ext z1 w1
end ProPGrothendieck.CurvesOverTowers
