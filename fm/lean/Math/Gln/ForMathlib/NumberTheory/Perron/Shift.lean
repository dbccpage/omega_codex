import Gln.ForMathlib.NumberTheory.Perron.Riesz

open Complex MeasureTheory Set intervalIntegral

namespace Science.Perron

private lemma pi_div_two_sub_arctan_le {T : ℝ} (hT : 0 < T) : Real.pi / 2 - Real.arctan T ≤ 1 / T := by
  rw [← Real.arctan_inv_of_pos hT, one_div]
  have h0 : 0 ≤ Real.arctan T⁻¹ := by
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone (by positivity)
  have := Real.le_tan h0 (Real.arctan_lt_pi_div_two _)
  rwa [Real.tan_arctan] at this

private lemma norm_integral_sub_le {f : ℝ → ℂ} {C T : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hf : Integrable f)
    (h : ∀ t, ‖f t‖ ≤ C * (1 + t ^ 2)⁻¹) : ‖(∫ t, f t) - ∫ t in (-T)..T, f t‖ ≤ 2 * C / T := by
  have hi : Integrable fun t : ℝ => C * (1 + t ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul C
  rw [← integral_Iic_add_Ioi (b := T) hf.integrableOn hf.integrableOn,
    ← integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  have h1 : ‖∫ t in Ioi T, f t‖ ≤ C * (1 / T) := by
    refine (norm_integral_le_of_norm_le hi.integrableOn (.of_forall h)).trans ?_
    rw [MeasureTheory.integral_const_mul, integral_Ioi_inv_one_add_sq]
    gcongr; exact pi_div_two_sub_arctan_le hT
  have h2 : ‖∫ t in Iic (-T), f t‖ ≤ C * (1 / T) := by
    refine (norm_integral_le_of_norm_le hi.integrableOn (.of_forall h)).trans ?_
    rw [MeasureTheory.integral_const_mul, integral_Iic_inv_one_add_sq, Real.arctan_neg]
    gcongr; linarith [pi_div_two_sub_arctan_le hT]
  calc _ = ‖(∫ t in Ioi T, f t) + ∫ t in Iic (-T), f t‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ C * (1 / T) + C * (1 / T) := add_le_add h1 h2
    _ = _ := by ring

private lemma norm_integrand_le {x u t M : ℝ} (hx : 0 < x) (hu : 1 / 2 ≤ u) {z : ℂ} (hz : ‖z‖ ≤ M) :
    ‖(x : ℂ) ^ (u + t * I : ℂ) * z * (1 / ((u + t * I) * (u + t * I + 1)))‖ ≤ 4 * M * x ^ u * (1 + t ^ 2)⁻¹ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hz
  rw [norm_mul, norm_mul, norm_cpow_line hx]
  calc _ ≤ x ^ u * M * (4 * (1 + t ^ 2)⁻¹) := by gcongr; exact norm_inv_mul_add_one_le hu t
    _ = _ := by ring

private lemma norm_segment_le {G : ℂ → ℂ} {a σ T B x : ℝ} (ha : 1 / 2 ≤ a) (haσ : a ≤ σ) (hσ : σ ≤ 2) (hT : 1 ≤ T)
    (hx : 1 ≤ x) (hG : DifferentiableOn ℂ G (Icc a σ ×ℂ Icc (-T) T))
    (hB : ∀ s ∈ Icc a σ ×ℂ Icc (-T) T, ‖G s‖ ≤ B) :
    ‖∫ t in (-T)..T, (x : ℂ) ^ (σ + t * I : ℂ) * G (σ + t * I) * (1 / ((σ + t * I) * (σ + t * I + 1)))‖ ≤
      16 * B * x ^ a + 16 * B * x ^ σ / T := by
  have hx0 : 0 < x := by linarith
  have hTT : -T ≤ T := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (a : ℂ) (by simp [mem_reProdIm, haσ]; linarith))
  set f : ℂ → ℂ := fun s => (x : ℂ) ^ s * G s * (1 / (s * (s + 1))) with hf
  have key := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, -T⟩ ⟨σ, T⟩ (by
    simp only [uIcc_of_le haσ, uIcc_of_le hTT]
    refine DifferentiableOn.mul (DifferentiableOn.mul ?_ hG) ?_
    · exact (differentiable_id.const_cpow (.inl (by exact_mod_cast hx0.ne'))).differentiableOn
    · refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun s hs => ne_zero_of_re ?_
      linarith [hs.1.1])
  simp only at key
  have hh : ∀ t : ℝ, |t| = T → ‖∫ u in a..σ, f (u + t * I)‖ ≤ 8 * B * x ^ σ / T := by
    intro t ht
    have := norm_integral_le_of_norm_le_const (a := a) (b := σ) (C := 4 * B * x ^ σ / T)
      (f := fun u : ℝ => f (u + t * I)) (fun u hu => by
        rw [uIoc_of_le haσ] at hu
        refine (norm_integrand_le hx0 (by linarith [hu.1]) (hB _ ?_)).trans ?_
        · simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            add_zero, add_im, mul_im, zero_add]
          exact ⟨⟨hu.1.le, hu.2⟩, abs_le.1 ht.le⟩
        · rw [div_eq_mul_inv]
          have : T ≤ 1 + t ^ 2 := by rw [← sq_abs, ht]; nlinarith
          gcongr
          exact hu.2)
    refine this.trans ?_
    have : |σ - a| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    calc _ ≤ 4 * B * x ^ σ / T * 2 := by gcongr
      _ = _ := by ring
  have hl : ‖∫ t in (-T)..T, f (a + t * I)‖ ≤ 16 * B * x ^ a := by
    have hi : Integrable fun t : ℝ => 4 * B * x ^ a * (1 + t ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul _
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t : ℝ => 4 * B * x ^ a * (1 + t ^ 2)⁻¹) hTT
      (.of_forall fun t ht => norm_integrand_le hx0 ha (hB _ ?_)) hi.intervalIntegrable).trans ?_
    · simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      exact ⟨⟨le_rfl, haσ⟩, ht.1.le, ht.2⟩
    · rw [integral_of_le hTT]
      refine (setIntegral_le_integral hi (.of_forall fun t => by positivity)).trans ?_
      rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]
      calc _ ≤ 4 * B * x ^ a * 4 := by gcongr; exact Real.pi_le_four
        _ = _ := by ring
  have h1 := hh (-T) (by rw [abs_neg, abs_of_nonneg (by linarith)])
  have h2 := hh T (abs_of_nonneg (by linarith))
  have e : I • ∫ t in (-T)..T, f (σ + t * I) = I • (∫ t in (-T)..T, f (a + t * I)) +
      (∫ u in a..σ, f (u + T * I)) - ∫ u in a..σ, f (u + (-T : ℝ) * I) := by
    linear_combination key
  have e' := congrArg norm e
  rw [norm_smul, norm_I, one_mul] at e'
  change ‖∫ t in (-T)..T, f (σ + t * I)‖ ≤ _
  rw [e']
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_I, one_mul]
  calc _ ≤ 16 * B * x ^ a + 8 * B * x ^ σ / T + 8 * B * x ^ σ / T := by gcongr
    _ = _ := by ring

lemma norm_integral_le_of_rect {G : ℂ → ℂ} {H : ℝ → ℂ} {a σ T B M x : ℝ} (ha : 1 / 2 ≤ a) (haσ : a ≤ σ)
    (hσ : σ ≤ 2) (hT : 1 ≤ T) (hx : 1 ≤ x) (hG : DifferentiableOn ℂ G (Icc a σ ×ℂ Icc (-T) T))
    (hB : ∀ s ∈ Icc a σ ×ℂ Icc (-T) T, ‖G s‖ ≤ B) (hH : Continuous H) (hM : ∀ t, ‖H t‖ ≤ M)
    (hGH : ∀ t ∈ Icc (-T) T, G (σ + t * I) = H t) :
    ‖∫ t : ℝ, (x : ℂ) ^ (σ + t * I : ℂ) * H t * (1 / ((σ + t * I) * (σ + t * I + 1)))‖ ≤
      16 * B * x ^ a + (16 * B + 8 * M) * x ^ σ / T := by
  have hx0 : 0 < x := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h1 := norm_integral_sub_le (T := T) (C := 4 * M * x ^ σ) (by linarith) (by positivity)
    (integrable_mul_kernel (σ := σ) (by linarith) hx0 hH hM) fun t => norm_integrand_le hx0 (by linarith) (hM t)
  have h2 := norm_segment_le ha haσ hσ hT hx hG hB
  rw [intervalIntegral.integral_congr (g := fun t : ℝ =>
    (x : ℂ) ^ (σ + t * I : ℂ) * H t * (1 / ((σ + t * I) * (σ + t * I + 1)))) (fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht
      simp only [hGH t ht])] at h2
  refine (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add h2 h1).trans (le_of_eq ?_))
  ring

end Science.Perron
