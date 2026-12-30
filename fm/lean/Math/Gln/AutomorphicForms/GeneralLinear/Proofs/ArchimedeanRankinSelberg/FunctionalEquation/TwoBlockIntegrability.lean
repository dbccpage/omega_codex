import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FunctionalEquation.TwoBlockDomination

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwoBlockProductFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {i l n : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma iterated_group_integral_eq_matrix_integral (μ : Measure 𝕜) (G : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) :
    GeneralLinearIntegral μ (fun m₁ => GeneralLinearIntegral μ (G m₁)) = ∫ x₁, ∫ x₂, E2 G (x₁, x₂) / ((md (of x₁).det ^ i * md (of x₂).det ^ l : ℝ) : ℂ) ∂muM μ l l ∂muM μ i i := by
  unfold GeneralLinearIntegral
  congr 1
  funext x₁
  by_cases h1 : IsUnit (of x₁)
  · have e : ex0 (fun m₁ => ∫ x : Mx l 𝕜, ex0 (G m₁) x / md (of x).det ^ l ∂muM μ l l) x₁ = ∫ x : Mx l 𝕜, ex0 (G h1.unit) x / md (of x).det ^ l ∂muM μ l l := by
      simp [ex0, h1]
    rw [e, ← integral_div]
    congr 1
    funext x₂
    have e2 : E2 G (x₁, x₂) = ex0 (G h1.unit) x₂ := by simp [E2, ex0, h1]
    rw [e2, div_div]; push_cast; rw [mul_comm]
  · have e : ex0 (fun m₁ => ∫ x : Mx l 𝕜, ex0 (G m₁) x / md (of x).det ^ l ∂muM μ l l) x₁ = 0 := by simp [ex0, h1]
    rw [e, zero_div]
    symm
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun x₂ => ?_
    show E2 G (x₁, x₂) / _ = 0
    rw [E2_n1 G _ h1, zero_div]

lemma iteratedGLIntegral_swap_eq_double_integral (μ : Measure 𝕜) (G : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) :
    GeneralLinearIntegral μ (fun m₂ => GeneralLinearIntegral μ fun m₁ => G m₁ m₂) = ∫ x₂, ∫ x₁, E2 G (x₁, x₂) / ((md (of x₁).det ^ i * md (of x₂).det ^ l : ℝ) : ℂ) ∂muM μ i i ∂muM μ l l := by
  unfold GeneralLinearIntegral
  congr 1
  funext x₂
  by_cases h2 : IsUnit (of x₂)
  · have e : ex0 (fun m₂ => ∫ x : Mx i 𝕜, ex0 (fun m₁ => G m₁ m₂) x / md (of x).det ^ i ∂muM μ i i) x₂ = ∫ x : Mx i 𝕜, ex0 (fun m₁ => G m₁ h2.unit) x / md (of x).det ^ i ∂muM μ i i := by
      simp [ex0, h2]
    rw [e, ← integral_div]
    congr 1
    funext x₁
    have e2 : E2 G (x₁, x₂) = ex0 (fun m₁ => G m₁ h2.unit) x₁ := by simp [E2, ex0, h2]
    rw [e2, div_div]; push_cast; rfl
  · have e : ex0 (fun m₂ => ∫ x : Mx i 𝕜, ex0 (fun m₁ => G m₁ m₂) x / md (of x).det ^ i ∂muM μ i i) x₂ = 0 := by simp [ex0, h2]
    rw [e, zero_div]
    symm
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun x₁ => ?_
    show E2 G (x₁, x₂) / _ = 0
    rw [E2_n2 G _ h2, zero_div]

lemma iteratedGLIntegral_comm (μ : Measure 𝕜) [SigmaFinite μ] (G : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) (h : IntegrableOnGLProduct μ G) :
    GeneralLinearIntegral μ (fun m₁ => GeneralLinearIntegral μ (G m₁)) = GeneralLinearIntegral μ (fun m₂ => GeneralLinearIntegral μ fun m₁ => G m₁ m₂) := by
  have := sfM μ i i
  have := sfM μ l l
  rw [iterated_group_integral_eq_matrix_integral, iteratedGLIntegral_swap_eq_double_integral]
  exact integral_integral_swap (f := fun x₁ x₂ => E2 G (x₁, x₂) / ((md (of x₁).det ^ i * md (of x₂).det ^ l : ℝ) : ℂ)) h

lemma glIntegral_mul_const (μ : Measure 𝕜) (F : GL (Fin n) 𝕜 → ℂ) (c : ℂ) : GeneralLinearIntegral μ (fun x => F x * c) = GeneralLinearIntegral μ F * c := by
  unfold GeneralLinearIntegral
  rw [← integral_mul_const]
  congr 1
  funext x
  have : ex0 (fun x => F x * c) x = ex0 F x * c := by unfold ex0; split_ifs <;> simp
  rw [this, mul_div_right_comm]

lemma md_pos {x : 𝕜} (h : x ≠ 0) : 0 < md x := pow_pos (norm_pos_iff.2 h) _

lemma two_block_integrand_aux (hgi : GLProductIntegralConvergence) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (Xf : Mx i 𝕜 × Mx l 𝕜 → ℂ) (hX : IsContinuousRapidlyDecreasing₂ Xf) (θ : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) (hθ : HasModerateGrowthTwoVariables θ)
    (k₁ k₂ : 𝕜ˣ → ℂ) (h1 : IsRapidDecayAtZeroAndInfinity k₁) (h2 : IsRapidDecayAtZeroAndInfinity k₂) (ρ₁ ρ₂ : ℝ) (e₁ e₂ : Bool) :
    IntegrableOnGLProduct μ fun m₁ m₂ => Xf (m₁.val, m₂.val) * θ (if e₁ then m₁⁻¹ else m₁) (if e₂ then m₂⁻¹ else m₂) * (k₁ (dt m₁) * k₂ (dt m₂)) *
      (((md (dt m₁).val ^ ρ₁ : ℝ) : ℂ) * ((md (dt m₂).val ^ ρ₂ : ℝ) : ℂ)) := by
  obtain ⟨σ, hσ⟩ := hgi 𝕜 μ hμ i l Xf θ hX hθ ρ₁ ρ₂
  have h0 := hσ σ σ le_rfl le_rfl e₁ e₂
  obtain ⟨C₁, hC₁⟩ := h1.2 σ
  obtain ⟨C₂, hC₂⟩ := h2.2 σ
  have := sc (𝕜 := 𝕜) (n := i)
  have := sc (𝕜 := 𝕜) (n := l)
  have hmd : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop
  refine dom μ _ _ ?_ h0 (C₁ * C₂) fun m₁ m₂ => ?_
  · refine Measurable.mul (Measurable.mul (Measurable.mul ?_ ?_) ?_) ?_
    · exact (hX.1.comp ((show Continuous fun x : GL (Fin i) 𝕜 => (x.val : Mx i 𝕜) from Units.continuous_val).comp continuous_fst |>.prodMk
        ((show Continuous fun x : GL (Fin l) 𝕜 => (x.val : Mx l 𝕜) from Units.continuous_val).comp continuous_snd))).measurable
    · have c1 : Continuous fun m : GL (Fin i) 𝕜 => if e₁ then m⁻¹ else m := by cases e₁ <;> simp <;> fun_prop
      have c2 : Continuous fun m : GL (Fin l) 𝕜 => if e₂ then m⁻¹ else m := by cases e₂ <;> simp <;> fun_prop
      exact (hθ.1.comp ((c1.comp continuous_fst).prodMk (c2.comp continuous_snd))).measurable
    · exact (((h1.1.comp detUnit_continuous).comp continuous_fst).mul ((h2.1.comp detUnit_continuous).comp continuous_snd)).measurable
    · exact (Complex.measurable_ofReal.comp (((hmd.comp (Units.continuous_val.comp detUnit_continuous)).comp continuous_fst).measurable.pow_const _)).mul
        (Complex.measurable_ofReal.comp (((hmd.comp (Units.continuous_val.comp detUnit_continuous)).comp continuous_snd).measurable.pow_const _))
  · have p1 : 0 < md (dt m₁).val := md_pos (Units.ne_zero _)
    have p2 : 0 < md (dt m₂).val := md_pos (Units.ne_zero _)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg p1.le _), Real.norm_of_nonneg (Real.rpow_nonneg p2.le _), Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg p1.le _) (Real.rpow_nonneg p2.le _)), Real.rpow_add p1, Real.rpow_add p2]
    have q : ‖k₁ (dt m₁)‖ * ‖k₂ (dt m₂)‖ ≤ (C₁ * md (dt m₁).val ^ σ) * (C₂ * md (dt m₂).val ^ σ) :=
      mul_le_mul (hC₁ _) (hC₂ _) (norm_nonneg _) ((norm_nonneg _).trans (hC₁ _))
    have nn : 0 ≤ ‖Xf (m₁.val, m₂.val)‖ * ‖θ (if e₁ then m₁⁻¹ else m₁) (if e₂ then m₂⁻¹ else m₂)‖ * (md (dt m₁).val ^ ρ₁ * md (dt m₂).val ^ ρ₂) := by positivity
    calc _ = (‖k₁ (dt m₁)‖ * ‖k₂ (dt m₂)‖) * (‖Xf (m₁.val, m₂.val)‖ * ‖θ (if e₁ then m₁⁻¹ else m₁) (if e₂ then m₂⁻¹ else m₂)‖ * (md (dt m₁).val ^ ρ₁ * md (dt m₂).val ^ ρ₂)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right q nn
      _ = _ := by ring

end GeneralLinearForms.Proofs₂.TwoBlockProductFunctionalEquation
