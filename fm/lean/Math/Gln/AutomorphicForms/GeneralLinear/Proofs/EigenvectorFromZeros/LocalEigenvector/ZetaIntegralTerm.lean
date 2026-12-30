import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.ZetaIntegralExpansion

open Matrix MeasureTheory Complex
open scoped Classical Topology ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalEigenvectorZetaIntegral
open GeneralLinearForms.GodementJacquet

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {m : ℕ}

theorem measurableSet_setOf_PO (c : ℝ) : MeasurableSet {x : Mx (m + 1) K | IsIntegralLastRowNear c x} := by
  have e : {x : Mx (m + 1) K | IsIntegralLastRowNear c x} = (⋂ a, ⋂ b, {x | ‖x a b‖ ≤ 1}) ∩
      ⋂ b, {x | ‖x (Fin.last m) b - if b = Fin.last m then 1 else 0‖ ≤ c} := by
    ext x; simp [IsIntegralLastRowNear]
  rw [e]
  exact ((isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_iInter fun b => isClosed_le (by fun_prop) continuous_const)).measurableSet

theorem Psi_meas (c : ℝ) : Measurable fun x : Mx (m + 1) K => if IsIntegralLastRowNear c x then (1 : ℂ) else 0 :=
  Measurable.ite (measurableSet_setOf_PO c) measurable_const measurable_const

theorem Psi_dec (c : ℝ) (N : ℕ) : ∃ C : ℝ, ∀ x : Mx (m + 1) K, ‖if IsIntegralLastRowNear c x then (1 : ℂ) else 0‖ * (1 + ‖x‖) ^ N ≤ C := by
  refine ⟨2 ^ N, fun x => ?_⟩
  split_ifs with h
  · have hx : ‖x‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro a; rw [pi_norm_le_iff_of_nonneg zero_le_one]; exact h.1 a
    rw [norm_one, one_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) N
  · rw [norm_zero, zero_mul]; positivity

theorem sz_nonneg (y : GL (Fin (m + 1)) K) : 0 ≤ sz y := by unfold sz; positivity

theorem hint_gen (μ : Measure K) (c : ℝ) (r : ℕ) (f : GL (Fin (m + 1)) K → ℂ) (hfm : Measurable (ex0 f)) (B : ℝ)
    (hB : ∀ x, ‖f x‖ ≤ B * sz x ^ r) (e : ℂ)
    (h1 : Integrable (fun x : Mx (m + 1) K => ex0 (fun y => (sz y : ℂ) ^ r) x * (if IsIntegralLastRowNear c x then 1 else 0) * Real.exp (e.re * Real.log ‖(of x).det‖)) (muM μ (m + 1) (m + 1))) :
    Integrable (fun x : Mx (m + 1) K => ex0 f x * (if IsIntegralLastRowNear c x then 1 else 0) * cexp (e * Real.log ‖(of x).det‖)) (muM μ (m + 1) (m + 1)) := by
  refine Integrable.mono' (h1.norm.const_mul B) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · apply Measurable.aestronglyMeasurable
    have hd : Continuous fun x : Mx (m + 1) K => (of x).det := Continuous.matrix_det continuous_id
    refine (hfm.mul (Psi_meas c)).mul (Complex.measurable_exp.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp (Real.measurable_log.comp hd.norm.measurable))))
  · have a1 : ‖ex0 f x‖ ≤ B * ‖ex0 (fun y => (sz y : ℂ) ^ r) x‖ := by
      unfold ex0
      by_cases h : IsUnit (of x)
      · rw [dif_pos h, dif_pos h, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sz_nonneg _)]; exact hB _
      · rw [dif_neg h, dif_neg h]; simp
    have a2 : ‖cexp (e * Real.log ‖(of x).det‖)‖ = ‖((Real.exp (e.re * Real.log ‖(of x).det‖) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      congr 1; simp
    rw [norm_mul, norm_mul, norm_mul, norm_mul, a2, ← mul_assoc, ← mul_assoc]
    gcongr

theorem term (Q : ℝ) (hQ : 0 < Q) (m : ℕ) (s α V F : ℂ) (vol : ℝ) (j : ℕ) (hV : V = vol) :
    V * F * (α * (Q : ℂ) ^ (-s)) ^ j = (((Q ^ j)⁻¹ ^ (m + 1 + 1) * vol : ℝ) : ℂ) *
      (((√Q : ℝ) ^ (m + 1) * α) ^ j * F * cexp ((s - ((m + 1 + 1 : ℕ) + 1) / 2) * Real.log (Q ^ j)⁻¹)) := by
  have h1 : cexp ((s - ((m + 1 + 1 : ℕ) + 1) / 2) * Real.log (Q ^ j)⁻¹) = cexp ((s - ((m + 1 + 1 : ℕ) + 1) / 2) * (Real.log Q⁻¹ : ℝ)) ^ j := by
    rw [← inv_pow, Real.log_pow, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : (Q ^ j)⁻¹ ^ (m + 1 + 1) = (Q⁻¹ ^ (m + 1 + 1)) ^ j := by
    rw [← inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  rw [h1, h2, ← sqrt_pow_mul_cexp_eq_cpow_neg Q hQ m s, hV]
  push_cast
  ring

end GeneralLinearForms.Proofs₂.LocalEigenvectorZetaIntegral
