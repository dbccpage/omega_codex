import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy

lemma rpow_log_le {r σ σ0 : ℝ} (hr : 0 < r) (h1 : σ ≤ σ0 + 1) (h2 : σ0 - 1 ≤ σ) :
    r ^ σ * |Real.log r| ≤ r ^ (σ0 + 2) + r ^ (σ0 - 2) := by
  rcases le_or_gt 1 r with h | h
  · have hl : |Real.log r| ≤ r := by
      rw [abs_of_nonneg (Real.log_nonneg h)]
      linarith [Real.log_le_sub_one_of_pos hr]
    have ha : r ^ σ ≤ r ^ (σ0 + 1) := Real.rpow_le_rpow_of_exponent_le h h1
    have hb : r ^ (σ0 + 2) = r ^ (σ0 + 1) * r := by
      rw [show σ0 + 2 = (σ0 + 1) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
    have : r ^ σ * |Real.log r| ≤ r ^ (σ0 + 1) * r :=
      mul_le_mul ha hl (abs_nonneg _) (Real.rpow_nonneg hr.le _)
    linarith [Real.rpow_nonneg hr.le (σ0 - 2)]
  · have hl : |Real.log r| ≤ r⁻¹ := by
      rw [abs_of_nonpos (Real.log_nonpos hr.le h.le), ← Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hr)]
    have ha : r ^ σ ≤ r ^ (σ0 - 1) := Real.rpow_le_rpow_of_exponent_ge hr h.le h2
    have hb : r ^ (σ0 - 2) = r ^ (σ0 - 1) * r⁻¹ := by
      rw [show σ0 - 2 = (σ0 - 1) + (-1) by ring, Real.rpow_add hr, Real.rpow_neg_one]
    have : r ^ σ * |Real.log r| ≤ r ^ (σ0 - 1) * r⁻¹ :=
      mul_le_mul ha hl (abs_nonneg _) (Real.rpow_nonneg hr.le _)
    linarith [Real.rpow_nonneg hr.le (σ0 + 2)]

theorem diff_of_int {α : Type*} [MeasurableSpace α] {ν : Measure α} (g : α → ℝ) (F : α → ℂ)
    (hg : ∀ᵐ z ∂ν, 0 < g z) (hint : ∀ s : ℂ, Integrable (fun z => ((g z : ℂ)) ^ s * F z) ν) :
    Differentiable ℂ (fun s : ℂ => ∫ z, ((g z : ℂ)) ^ s * F z ∂ν) := by
  intro s0
  set G : ℂ → α → ℂ := fun s z => ((g z : ℂ)) ^ s * F z with hGdef
  set G' : ℂ → α → ℂ := fun s z => ((g z : ℂ)) ^ s * Complex.log (g z) * F z with hG'def
  have hd : ∀ z, 0 < g z → ∀ s, HasDerivAt (fun s => G s z) (G' s z) s := by
    intro z hz s
    have h := ((hasDerivAt_id s).const_cpow (c := ((g z : ℂ)))
      (Or.inl (by exact_mod_cast hz.ne'))).mul_const (F z)
    simpa [G, G'] using h
  have hs : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h0 := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      refine (by simpa using h0 : Tendsto _ atTop (𝓝 (0 : ℂ))).congr fun n => ?_
      simp
    · exact inv_ne_zero (Nat.cast_add_one_ne_zero n)
  have hmeas' : AEStronglyMeasurable (G' s0) ν := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun (n : ℕ) z => ((n : ℂ) + 1) • (G (s0 + ((n : ℂ) + 1)⁻¹) z - G s0 z)) ?_ ?_
    · intro n
      exact ((hint _).aestronglyMeasurable.sub (hint s0).aestronglyMeasurable).const_smul ((n : ℂ) + 1)
    · filter_upwards [hg] with z hz
      have ht := ((hd z hz s0).tendsto_slope_zero).comp hs
      refine ht.congr fun n => ?_
      simp only [Function.comp_def, inv_inv]
  have hb := (hint (s0 + 2)).norm.add (hint (s0 - 2)).norm
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G') (x₀ := s0)
    (bound := fun z => ‖G (s0 + 2) z‖ + ‖G (s0 - 2) z‖) (s := ball s0 1) (ball_mem_nhds s0 one_pos)
    (Eventually.of_forall fun s => (hint s).aestronglyMeasurable) (hint s0) hmeas' ?_ hb ?_
  · exact key.2.differentiableAt
  · filter_upwards [hg] with z hz s hs
    have hre : |s.re - s0.re| < 1 := by
      have h1 : dist s s0 < 1 := mem_ball.mp hs
      calc |s.re - s0.re| = |(s - s0).re| := by simp
        _ ≤ ‖s - s0‖ := Complex.abs_re_le_norm _
        _ < 1 := by rwa [← dist_eq_norm]
    have hl := rpow_log_le hz (σ := s.re) (σ0 := s0.re) (by linarith [(abs_lt.mp hre).2])
      (by linarith [(abs_lt.mp hre).1])
    have hlog : Complex.log (g z) = ((Real.log (g z) : ℝ) : ℂ) := (Complex.ofReal_log hz.le).symm
    simp only [G, G', norm_mul, norm_cpow_eq_rpow_re_of_pos hz, hlog, Complex.norm_real,
      Real.norm_eq_abs, Complex.add_re, Complex.sub_re, Complex.re_ofNat]
    calc g z ^ s.re * |Real.log (g z)| * ‖F z‖ = (g z ^ s.re * |Real.log (g z)|) * ‖F z‖ := by ring
      _ ≤ (g z ^ (s0.re + 2) + g z ^ (s0.re - 2)) * ‖F z‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
      _ = _ := by ring
  · filter_upwards [hg] with z hz s _
    exact hd z hz s

theorem diff_of_int' {α : Type*} [MeasurableSpace α] {ν : Measure α} (G : ℂ → α → ℂ) (g : α → ℝ)
    (hG : ∀ s z, G s z = ((g z : ℂ)) ^ s * G 0 z)
    (hg : ∀ᵐ z ∂ν, 0 < g z) (hint : ∀ s : ℂ, Integrable (G s) ν) :
    Differentiable ℂ (fun s : ℂ => ∫ z, G s z ∂ν) := by
  have e : (fun s : ℂ => ∫ z, G s z ∂ν) = fun s : ℂ => ∫ z, ((g z : ℂ)) ^ s * G 0 z ∂ν := by
    funext s; congr 1; funext z; exact hG s z
  rw [e]
  refine diff_of_int g (G 0) hg fun s => ?_
  have e2 : G s = fun z => ((g z : ℂ)) ^ s * G 0 z := funext (hG s)
  rw [← e2]; exact hint s

end ArtinGaloisProofs.ThetaIntegralHolomorphy
