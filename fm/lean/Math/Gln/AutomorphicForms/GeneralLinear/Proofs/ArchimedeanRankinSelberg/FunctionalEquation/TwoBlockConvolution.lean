import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FunctionalEquation.TwoBlockFubini

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwoBlockFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.MellinTransformFubini

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] [BorelSpace 𝕜ˣ]
  (ν : Measure 𝕜ˣ) [ν.IsHaarMeasure] (hk : ∀ k : 𝕜ˣ → ℂ, (IUc μ k ↔ Integrable k ν) ∧ UnitsIntegral μ k = ∫ t, k t ∂ν)

include hk in
lemma tr (g₁ g₂ : 𝕜ˣ → ℂ) (a t₁ t₂ : 𝕜ˣ) : cvU μ g₁ g₂ (a * (t₁ * t₂)) = ∫ u, g₁ (u * t₁) * g₂ (a / u * t₂) ∂ν := by
  unfold cvU
  rw [(hk _).2, ← integral_mul_left_eq_self _ t₁]
  congr 1; funext u
  have : a * (t₁ * t₂) / (t₁ * u) = a / u * t₂ := by
    rw [mul_left_comm, mul_div_mul_left_eq_div, div_mul_eq_mul_div]
  rw [this, mul_comm t₁ u]

include hk in
lemma integrable_kernel_convolution (hch : ModulusCharacterKernelRules) {R₁ R₂ : 𝕜ˣ → ℂ} (h₁ : IsRapidDecayAtZeroAndInfinity R₁) (h₂ : IsRapidDecayAtZeroAndInfinity R₂) (a t₁ t₂ : 𝕜ˣ) :
    Integrable (fun u => R₁ (u * t₁) * R₂ (a / u * t₂)) ν := by
  have e1 := ((hch 𝕜).2.2.2.2.2.2.2 R₁ h₁).2.2.1 t₁
  have e2 := ((hch 𝕜).2.2.2.2.2.2.2 R₂ h₂).2.2.2.1 (a * t₂)
  have := kdI μ ν hk _ (kernelDecay_mul_fun e1 e2)
  refine this.congr (ae_of_all _ fun u => ?_)
  simp only
  rw [mul_comm t₁ u, div_mul_eq_mul_div]

include hk in
lemma exists_bound_kernel_convolution (hcv : ArchimedeanWhittakerIntegrals.UnitsConvolutionRules) {R₁ R₂ : 𝕜ˣ → ℂ} (h₁ : IsRapidDecayAtZeroAndInfinity R₁) (h₂ : IsRapidDecayAtZeroAndInfinity R₂) :
    ∃ C : ℝ, ∀ a t₁ t₂ : 𝕜ˣ, ∫ u, ‖R₁ (u * t₁) * R₂ (a / u * t₂)‖ ∂ν ≤ C := by
  obtain ⟨C, hC⟩ := (hcv 𝕜 μ inferInstance _ _ (kernelDecay_ofReal_norm h₁) (kernelDecay_ofReal_norm h₂)).2.1.2 0
  refine ⟨C, fun a t₁ t₂ => ?_⟩
  have e : ((∫ u, ‖R₁ (u * t₁) * R₂ (a / u * t₂)‖ ∂ν : ℝ) : ℂ)
      = cvU μ (fun t => ((‖R₁ t‖ : ℝ) : ℂ)) (fun t => ((‖R₂ t‖ : ℝ) : ℂ)) (a * (t₁ * t₂)) := by
    rw [tr μ ν hk, ← integral_complex_ofReal]
    congr 1; funext u
    rw [norm_mul]; push_cast; rfl
  have h := hC (a * (t₁ * t₂))
  rw [← e, Real.rpow_zero, mul_one, Complex.norm_real] at h
  exact (le_abs_self _).trans h

def kk {i l : ℕ} (c₀ : ℂ) (R₁ R₂ : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (q : (Mx i 𝕜 × Mx l 𝕜) × 𝕜ˣ) : ℂ :=
  c₀ * (ez R₁ (q.2.val * (of q.1.1).det) * ez R₂ ((a / q.2).val * (of q.1.2).det))

lemma kk_apply_of_det_eq_unit {i l : ℕ} (c₀ : ℂ) (R₁ R₂ : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (p : Mx i 𝕜 × Mx l 𝕜) (t₁ t₂ : 𝕜ˣ) (e₁ : (of p.1).det = t₁.val)
    (e₂ : (of p.2).det = t₂.val) (u : 𝕜ˣ) : kk c₀ R₁ R₂ a (p, u) = c₀ * (R₁ (u * t₁) * R₂ (a / u * t₂)) := by
  unfold kk
  simp only [e₁, e₂]
  rw [← Units.val_mul, ← Units.val_mul, extendUnits_val, extendUnits_val]

lemma kk_apply_generalLinear {i l : ℕ} (c₀ : ℂ) (R₁ R₂ : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (m₁ : GL (Fin i) 𝕜) (m₂ : GL (Fin l) 𝕜) (u : 𝕜ˣ) :
    kk c₀ R₁ R₂ a ((m₁.val, m₂.val), u) = c₀ * (R₁ (u * dt m₁) * R₂ (a / u * dt m₂)) :=
  kk_apply_of_det_eq_unit c₀ R₁ R₂ a (m₁.val, m₂.val) (dt m₁) (dt m₂) rfl rfl u

lemma kk_eq_zero_or_exists_eq_mul {i l : ℕ} (c₀ : ℂ) (R₁ R₂ : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (p : Mx i 𝕜 × Mx l 𝕜) :
    (∀ u, kk c₀ R₁ R₂ a (p, u) = 0) ∨ ∃ t₁ t₂ : 𝕜ˣ, ∀ u, kk c₀ R₁ R₂ a (p, u) = c₀ * (R₁ (u * t₁) * R₂ (a / u * t₂)) := by
  by_cases h1 : (of p.1).det = 0
  · left; intro u; simp [kk, h1, extendUnits_zero]
  by_cases h2 : (of p.2).det = 0
  · left; intro u; simp [kk, h2, extendUnits_zero]
  · exact Or.inr ⟨Units.mk0 _ h1, Units.mk0 _ h2, kk_apply_of_det_eq_unit c₀ R₁ R₂ a p _ _ rfl rfl⟩

lemma det_meas (n : ℕ) : Measurable fun x : Mx n 𝕜 => (of x).det :=
  by
  have hd : Continuous fun M : Mx n 𝕜 => (of M).det := Continuous.matrix_det continuous_id
  have : SecondCountableTopology 𝕜 := inferInstance
  have : BorelSpace (Fin n → 𝕜) := inferInstance
  have : BorelSpace (Mx n 𝕜) := inferInstance
  exact hd.measurable

lemma measurable_kk {i l : ℕ} (c₀ : ℂ) {R₁ R₂ : 𝕜ˣ → ℂ} (h₁ : Continuous R₁) (h₂ : Continuous R₂) (a : 𝕜ˣ) :
    Measurable (kk (i := i) (l := l) c₀ R₁ R₂ a) := by
  unfold kk
  refine measurable_const.mul (Measurable.mul ?_ ?_)
  · refine (measurable_extendUnits R₁ h₁).comp (Measurable.mul ?_ ?_)
    · exact Units.continuous_val.measurable.comp measurable_snd
    · exact (det_meas i).comp (measurable_fst.comp measurable_fst)
  · refine (measurable_extendUnits R₂ h₂).comp (Measurable.mul ?_ ?_)
    · exact (Units.continuous_val.comp (continuous_const.div' continuous_id)).measurable.comp measurable_snd
    · exact (det_meas l).comp (measurable_snd.comp measurable_fst)

include hk in
lemma integrable_mul_kk (hch : ModulusCharacterKernelRules) (hcv : ArchimedeanWhittakerIntegrals.UnitsConvolutionRules) {i l : ℕ} (c₀ : ℂ) {R₁ R₂ : 𝕜ˣ → ℂ} (h₁ : IsRapidDecayAtZeroAndInfinity R₁) (h₂ : IsRapidDecayAtZeroAndInfinity R₂) (a : 𝕜ˣ)
    (f : Mx i 𝕜 × Mx l 𝕜 → ℂ) (hf : Integrable f ((muM μ i i).prod (muM μ l l))) :
    Integrable (fun q : (Mx i 𝕜 × Mx l 𝕜) × 𝕜ˣ => f q.1 * kk c₀ R₁ R₂ a q) (((muM μ i i).prod (muM μ l l)).prod ν) := by
  have := sfM μ i i
  have := sfM μ l l
  obtain ⟨C, hC⟩ := exists_bound_kernel_convolution μ ν hk hcv h₁ h₂
  have hC0 : 0 ≤ C := (integral_nonneg fun _ => norm_nonneg _).trans (hC 1 1 1)
  refine integrable_mul_kernel_prod _ ν f hf _ (measurable_kk c₀ h₁.1 h₂.1 a).aestronglyMeasurable (fun p => ?_) (‖c₀‖ * C) (fun p => ?_)
  · rcases kk_eq_zero_or_exists_eq_mul c₀ R₁ R₂ a p with h | ⟨t₁, t₂, h⟩
    · simp only [h]; exact integrable_zero _ _ _
    · simp only [h]; exact (integrable_kernel_convolution μ ν hk hch h₁ h₂ a t₁ t₂).const_mul _
  · rcases kk_eq_zero_or_exists_eq_mul c₀ R₁ R₂ a p with h | ⟨t₁, t₂, h⟩
    · simp only [h, norm_zero, integral_zero]; positivity
    · simp only [h]
      have : ∀ u, ‖c₀ * (R₁ (u * t₁) * R₂ (a / u * t₂))‖ = ‖c₀‖ * ‖R₁ (u * t₁) * R₂ (a / u * t₂)‖ := fun u => norm_mul _ _
      simp only [this]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hC a t₁ t₂) (norm_nonneg _)

include hk in
lemma side (hch : ModulusCharacterKernelRules) (hcv : ArchimedeanWhittakerIntegrals.UnitsConvolutionRules) {i l : ℕ} (c₀ : ℂ) {R₁ R₂ : 𝕜ˣ → ℂ} (h₁ : IsRapidDecayAtZeroAndInfinity R₁) (h₂ : IsRapidDecayAtZeroAndInfinity R₂) (a : 𝕜ˣ)
    (F : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) (hF : IntegrableOnGLProduct μ F) :
    GeneralLinearIntegral μ (fun m₁ => GeneralLinearIntegral μ fun m₂ => F m₁ m₂ * (c₀ * cvU μ R₁ R₂ (a * (dt m₁ * dt m₂)))) =
    ∫ u, GeneralLinearIntegral μ (fun m₁ => GeneralLinearIntegral μ fun m₂ => F m₁ m₂ * (c₀ * (R₁ (u * dt m₁) * R₂ (a / u * dt m₂)))) ∂ν := by
  have := sfM μ i i
  have := sfM μ l l
  have hI := integrable_mul_kk μ ν hk hch hcv c₀ h₁ h₂ a (J F) hF
  have e1 : ∀ u p, J (fun m₁ m₂ => F m₁ m₂ * (c₀ * (R₁ (u * dt m₁) * R₂ (a / u * dt m₂)))) p = J F p * kk c₀ R₁ R₂ a (p, u) :=
    fun u p => J_mul _ F (fun p => kk c₀ R₁ R₂ a (p, u))
      (fun m₁ m₂ => congrArg (F m₁ m₂ * ·) (kk_apply_generalLinear c₀ R₁ R₂ a m₁ m₂ u).symm) p
  have e2 : ∀ p, J (fun m₁ m₂ => F m₁ m₂ * (c₀ * cvU μ R₁ R₂ (a * (dt m₁ * dt m₂)))) p = ∫ u, J F p * kk c₀ R₁ R₂ a (p, u) ∂ν := by
    intro p
    rw [integral_const_mul]
    refine J_mul _ F (fun p => ∫ u, kk c₀ R₁ R₂ a (p, u) ∂ν) (fun m₁ m₂ => ?_) p
    have e : ∫ u, kk c₀ R₁ R₂ a ((m₁.val, m₂.val), u) ∂ν = c₀ * cvU μ R₁ R₂ (a * (dt m₁ * dt m₂)) := by
      rw [tr μ ν hk, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun u => kk_apply_generalLinear c₀ R₁ R₂ a m₁ m₂ u)
    exact congrArg (F m₁ m₂ * ·) e.symm
  rw [iterated_group_integral_eq_integral_prod μ _ (by simpa only [funext e2] using hI.integral_prod_left)]
  simp only [e2]
  rw [integral_integral_swap (f := fun p u => J F p * kk c₀ R₁ R₂ a (p, u)) hI]
  refine integral_congr_ae ?_
  filter_upwards [hI.prod_left_ae] with u hu
  rw [iterated_group_integral_eq_integral_prod μ _ (by simpa only [funext (e1 u)] using hu)]
  simp only [e1]

end GeneralLinearForms.Proofs₂.TwoBlockFunctionalEquation
