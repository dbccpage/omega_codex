import Mathlib
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace ArtinAllFieldsLemmas.DeformedThetaSumEntire

variable {I : Type} [Fintype I] [Nonempty I]

theorem orth_meas : MeasurableSet {t : I → ℝ | ∀ i, 0 < t i} := by
  have e : {t : I → ℝ | ∀ i, 0 < t i} = ⋂ i, {t | 0 < t i} := by ext t; simp
  rw [e]; exact .iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

theorem orth_pos : ∀ᵐ t ∂(volume.restrict {t : I → ℝ | ∀ i, 0 < t i}), ∀ i, 0 < t i :=
  ae_restrict_mem orth_meas

omit [Nonempty I] in
theorem integrable_exp {e : ℝ} (he : 0 < e) (C : ℝ) :
    IntegrableOn (fun t : I → ℝ => C * Real.exp (-e * ∑ i, t i)) {t | ∀ i, 0 < t i} := by
  have : volume.restrict {t : I → ℝ | ∀ i, 0 < t i} = Measure.pi fun _ => volume.restrict (Ioi (0 : ℝ)) := by
    rw [← Measure.restrict_pi_pi]; congr 1; ext; simp
  rw [IntegrableOn, this]
  refine Integrable.const_mul ?_ C
  have := Integrable.fintype_prod (μ := fun _ : I => volume.restrict (Ioi (0 : ℝ))) (f := fun _ x => Real.exp (-e * x))
    fun _ => exp_neg_integrableOn_Ioi 0 he
  simpa only [← Real.exp_sum, ← Finset.mul_sum] using this

theorem power_bound {D r : ℝ} {Q : ℕ} (hD : 0 < D) (hr : |r| ≤ Q) : D ^ r ≤ (D + D⁻¹) ^ Q := by
  have i0 := inv_pos.2 hD
  have u1 : 1 ≤ D + D⁻¹ := by
    rcases le_total 1 D with h | h
    · linarith
    · linarith [(one_le_inv₀ hD).2 h]
  rw [← Real.rpow_natCast (D + D⁻¹) Q]
  rcases le_total 0 r with h | h
  · exact (Real.rpow_le_rpow hD.le (by linarith) h).trans (Real.rpow_le_rpow_of_exponent_le u1 ((le_abs_self r).trans hr))
  · rw [← neg_neg r, Real.rpow_neg hD.le, ← Real.inv_rpow hD.le]
    exact (Real.rpow_le_rpow i0.le (by linarith) (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le u1 ((neg_le_abs r).trans hr))

theorem log_bound {D : ℝ} (hD : 0 < D) : |Real.log D| ≤ D + D⁻¹ := by
  have h1 := Real.log_le_sub_one_of_pos hD
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hD)
  rw [Real.log_inv] at h2
  exact abs_le.2 ⟨by linarith [inv_pos.2 hD], by linarith [inv_pos.2 hD]⟩

theorem dominated {Δ : (I → ℝ) → ℝ} {g : (I → ℝ) → ℂ} {lo hi : ℝ} {q : ℕ} (hlo : 0 < lo)
    (hΔ : ∀ t, (∀ i, 0 < t i) → lo * (∑ i, t i) ^ q ≤ Δ t ∧ Δ t ≤ hi * (∑ i, t i) ^ q)
    (hg : ∀ N : ℕ, ∃ C e : ℝ, 0 < e ∧ ∀ t, (∀ i, 0 < t i) → ‖g t‖ ≤ C * (∑ i, t i) ^ N * Real.exp (-e * ∑ i, t i)) (Q : ℕ) :
    ∃ C e : ℝ, 0 < e ∧ ∀ t, (∀ i, 0 < t i) → 0 < Δ t ∧ (Δ t + (Δ t)⁻¹) ^ (Q + 1) * ‖g t‖ ≤ C * Real.exp (-e * ∑ i, t i) := by
  obtain ⟨C, e, he, hC⟩ := hg (q * (Q + 1))
  set d : ℝ := e / 2 / (Q + 1 : ℕ)
  have d0 : 0 < d := by positivity
  refine ⟨(|hi| * ((2 * q).factorial / d ^ (2 * q)) + lo⁻¹) ^ (Q + 1) * |C|, e / 2, by positivity, fun t ht => ?_⟩
  set S := ∑ i, t i
  have S0 : 0 < S := Finset.sum_pos (fun i _ => ht i) Finset.univ_nonempty
  obtain ⟨l, h⟩ := hΔ t ht
  have D0 : 0 < Δ t := lt_of_lt_of_le (by positivity) l
  refine ⟨D0, ?_⟩
  have p : S ^ (2 * q) ≤ (2 * q).factorial / d ^ (2 * q) * Real.exp (d * S) := by
    have := Real.pow_div_factorial_le_exp (x := d * S) (by positivity) (2 * q)
    rw [div_le_iff₀ (by positivity), mul_pow] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have u : (Δ t + (Δ t)⁻¹) * S ^ q ≤ (|hi| * ((2 * q).factorial / d ^ (2 * q)) + lo⁻¹) * Real.exp (d * S) := by
    rw [add_mul, add_mul]
    refine add_le_add ?_ ?_
    · calc Δ t * S ^ q ≤ hi * S ^ q * S ^ q := by gcongr
        _ ≤ |hi| * S ^ (2 * q) := by rw [two_mul, pow_add, mul_assoc]; gcongr; exact le_abs_self _
        _ ≤ _ := by rw [mul_assoc]; gcongr
    · calc (Δ t)⁻¹ * S ^ q ≤ (lo * S ^ q)⁻¹ * S ^ q := by gcongr
        _ = lo⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
        _ ≤ _ := le_mul_of_one_le_right (inv_pos.2 hlo).le (Real.one_le_exp (by positivity))
  have := inv_pos.2 D0
  calc (Δ t + (Δ t)⁻¹) ^ (Q + 1) * ‖g t‖ ≤ (Δ t + (Δ t)⁻¹) ^ (Q + 1) * (|C| * S ^ (q * (Q + 1)) * Real.exp (-e * S)) := by
        refine mul_le_mul_of_nonneg_left ((hC t ht).trans ?_) (by positivity)
        gcongr; exact le_abs_self _
    _ = ((Δ t + (Δ t)⁻¹) * S ^ q) ^ (Q + 1) * |C| * Real.exp (-e * S) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ ((|hi| * ((2 * q).factorial / d ^ (2 * q)) + lo⁻¹) * Real.exp (d * S)) ^ (Q + 1) * |C| * Real.exp (-e * S) := by gcongr
    _ = _ := by
        have e1 : Real.exp (d * S) ^ (Q + 1) * Real.exp (-e * S) = Real.exp (-(e / 2) * S) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          simp only [d]
          field_simp
          ring
        rw [mul_pow, ← e1]; ring

theorem differentiable_orth {Δ : (I → ℝ) → ℝ} {g : (I → ℝ) → ℂ} (mΔ : Measurable Δ) (mg : Measurable g) {lo hi : ℝ} {q : ℕ}
    (hlo : 0 < lo) (hΔ : ∀ t, (∀ i, 0 < t i) → lo * (∑ i, t i) ^ q ≤ Δ t ∧ Δ t ≤ hi * (∑ i, t i) ^ q)
    (hg : ∀ N : ℕ, ∃ C e : ℝ, 0 < e ∧ ∀ t, (∀ i, 0 < t i) → ‖g t‖ ≤ C * (∑ i, t i) ^ N * Real.exp (-e * ∑ i, t i)) :
    Differentiable ℂ fun s : ℂ => ∫ t in {t : I → ℝ | ∀ i, 0 < t i}, (Δ t : ℂ) ^ s * g t := by
  intro s₀
  obtain ⟨Q, hQ⟩ := exists_nat_ge (|s₀.re| + 1)
  obtain ⟨C, e, he, hC⟩ := dominated hlo hΔ hg Q
  have near : ∀ s ∈ Metric.ball s₀ 1, |s.re| ≤ Q := fun s hs => by
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have h1 := Complex.abs_re_le_norm (s - s₀)
    rw [Complex.sub_re] at h1
    linarith [abs_sub_abs_le_abs_sub s.re s₀.re]
  have nb : ∀ t, (∀ i, 0 < t i) → ∀ s ∈ Metric.ball s₀ 1,
      ‖(Δ t : ℂ) ^ s * g t‖ ≤ C * Real.exp (-e * ∑ i, t i) ∧
      ‖(Δ t : ℂ) ^ s * Complex.log (Δ t) * g t‖ ≤ C * Real.exp (-e * ∑ i, t i) := by
    intro t ht s hs
    obtain ⟨D0, h⟩ := hC t ht
    have p := power_bound D0 (near s hs)
    have u1 : 1 ≤ Δ t + (Δ t)⁻¹ := by
      rcases le_total 1 (Δ t) with h | h
      · linarith [inv_pos.2 D0]
      · linarith [(one_le_inv₀ D0).2 h]
    constructor
    · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos D0]
      refine le_trans ?_ h
      gcongr
      exact p.trans (pow_le_pow_right₀ u1 (Nat.le_succ Q))
    · rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos D0, ← Complex.ofReal_log D0.le, Complex.norm_real, Real.norm_eq_abs]
      refine le_trans ?_ h
      rw [pow_succ]
      gcongr
      exact log_bound D0
  have meas : ∀ s : ℂ, Measurable fun t : I → ℝ => (Δ t : ℂ) ^ s * g t := fun s =>
    ((Complex.measurable_ofReal.comp mΔ).pow_const s).mul mg
  have bi : Integrable (fun t : I → ℝ => C * Real.exp (-e * ∑ i, t i)) (volume.restrict {t | ∀ i, 0 < t i}) := integrable_exp he C
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (s : ℂ) (t : I → ℝ) => (Δ t : ℂ) ^ s * g t)
    (F' := fun (s : ℂ) (t : I → ℝ) => (Δ t : ℂ) ^ s * Complex.log (Δ t) * g t) (Metric.ball_mem_nhds s₀ one_pos)
    (.of_forall fun s => (meas s).aestronglyMeasurable) ?_ ?_ ?_ bi ?_).2.differentiableAt
  · exact bi.mono' (meas s₀).aestronglyMeasurable (orth_pos.mono fun t ht => (nb t ht s₀ (Metric.mem_ball_self one_pos)).1)
  · exact ((((Complex.measurable_ofReal.comp mΔ).pow_const s₀).mul (Complex.measurable_log.comp (Complex.measurable_ofReal.comp mΔ))).mul mg).aestronglyMeasurable
  · exact orth_pos.mono fun t ht s hs => (nb t ht s hs).2
  · exact orth_pos.mono fun t ht s _ =>
      ((hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.2 (hC t ht).1.ne'))).mul_const (g t) |>.congr_deriv (by simp)

end ArtinAllFieldsLemmas.DeformedThetaSumEntire
