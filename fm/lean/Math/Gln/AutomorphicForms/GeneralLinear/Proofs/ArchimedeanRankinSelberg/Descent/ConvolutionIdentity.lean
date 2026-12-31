import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Descent.InversionInvariance

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.DescentLeftSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.ConvolutionFunctionalEquation GeneralLinearForms.Proofs₂.TateRankOneMatrixForm
variable {𝕜 : Type} [RCLike 𝕜]

lemma IU_const_mul [MeasurableSpace 𝕜] (μ : Measure 𝕜) (z : ℂ) (g : 𝕜ˣ → ℂ) : UnitsIntegral μ (fun t => z * g t) = z * UnitsIntegral μ g := by
  unfold UnitsIntegral
  rw [← integral_const_mul]
  congr 1; funext t
  split_ifs <;> ring

lemma glIntegral_const_mul [MeasurableSpace 𝕜] (μ : Measure 𝕜) {n : ℕ} (z : ℂ) (g : GL (Fin n) 𝕜 → ℂ) : GeneralLinearIntegral μ (fun t => z * g t) = z * GeneralLinearIntegral μ g := by
  unfold GeneralLinearIntegral
  rw [← integral_const_mul]
  congr 1; funext t
  unfold ex0
  split_ifs <;> ring

lemma kernelDecay_mul_modulus_div_char (hch : ModulusCharacterKernelRules) (x : CharacterEntry) (α : 𝕜 → ℂ) (h1 : Continuous α) (h2 : HasCompactSupport α) (h3 : (0 : 𝕜) ∉ tsupport α) :
    IsRapidDecayAtZeroAndInfinity (fun τ : 𝕜ˣ => α τ.val * md τ.val / ch x τ) := by
  obtain ⟨-, -, -, chr, -⟩ := hch 𝕜
  constructor
  · refine Continuous.div ((h1.comp Units.continuous_val).mul (continuous_ofReal.comp (modulus_continuous₄.comp Units.continuous_val))) (chr x).1 fun t => ((chr x).2.2 t t).2.1
  intro σ
  have hc : ContinuousOn (fun t : 𝕜 => ‖α t‖ * md t * (md t ^ x.2.re)⁻¹ * (md t ^ σ)⁻¹) (tsupport α) := by
    intro t ht
    have t0 : t ≠ 0 := fun h => h3 (h ▸ ht)
    have m0 : md t ≠ 0 := (md_pos t0).ne'
    have r : ∀ e : ℝ, ContinuousAt (fun t : 𝕜 => (md t ^ e)⁻¹) t := fun e =>
      (modulus_continuous₄.continuousAt.rpow_const (Or.inl m0)).inv₀ (Real.rpow_pos_of_pos (md_pos t0) _).ne'
    exact (((h1.norm.continuousAt.mul modulus_continuous₄.continuousAt).mul (r _)).mul (r _)).continuousWithinAt
  obtain ⟨C, hC⟩ := h2.isCompact.exists_bound_of_continuousOn hc
  refine ⟨max C 0, fun t => ?_⟩
  have mp := md_pos t.ne_zero
  have p1 := Real.rpow_pos_of_pos mp σ
  have p2 := Real.rpow_pos_of_pos mp x.2.re
  show ‖α t.val * md t.val / ch x t‖ ≤ _
  by_cases ht : t.val ∈ tsupport α
  · have := hC _ ht
    rw [Real.norm_eq_abs] at this
    have h4 := (le_abs_self _).trans this
    rw [norm_div, norm_mul, ((chr x).2.2 t t).2.2.2.2.1, norm_real, Real.norm_eq_abs, abs_of_pos mp]
    calc _ = (‖α t.val‖ * md t.val * (md t.val ^ x.2.re)⁻¹ * (md t.val ^ σ)⁻¹) * md t.val ^ σ := by field_simp
      _ ≤ max C 0 * _ := mul_le_mul_of_nonneg_right (h4.trans (le_max_left _ _)) p1.le
  · have : α t.val = 0 := image_eq_zero_of_notMem_tsupport ht
    rw [this]; simp only [zero_mul, zero_div, norm_zero]
    exact mul_nonneg (le_max_right _ _) p1.le

lemma star (hch : ModulusCharacterKernelRules) (hhu : UnitsIntegralIsHaar) (hcv : ArchimedeanWhittakerIntegrals.UnitsConvolutionRules) (hkd : FactorKernelDecayContourShift) (htk : TateWeakFunctionalEquation) (hfc : WeakEquationConvolution) [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)
    (hμ : IsSelfDualMeasure μ) (x : CharacterEntry) (j : ℤ) (kL : 𝕜ˣ → ℂ) (hkL : IsRapidDecayAtZeroAndInfinity kL) (α : 𝕜 → ℂ) (a₀ : 𝓢(Mx 1 𝕜, ℂ)) (tr : ∀ τ, MatrixFourierTransform₂ μ a₀ τ = α (τ 0 0)) (b : 𝕜ˣ) :
    cvU μ (fun u => a₀ (c u⁻¹.val) * ch x u⁻¹) (cvU μ (fun t => leftFactorKernel j t / ch x t) kL) b =
      cvU μ (fun τ => α τ.val * md τ.val / ch x τ) (cvU μ kL fun t => rightFactorKernel j t / ch x t) b := by
  have := hμ.1
  obtain ⟨-, -, -, chr, -, -, -, kd⟩ := hch 𝕜
  have c0 : ∀ t : 𝕜ˣ, ch x t ≠ 0 := fun t => ((chr x).2.2 t t).2.1
  have cm : ∀ t u : 𝕜ˣ, ch x (t * u) = ch x t * ch x u := fun t u => ((chr x).2.2 t u).1
  have ci : ∀ t : 𝕜ˣ, ch x t⁻¹ = (ch x t)⁻¹ := fun t => ((chr x).2.2 t t).2.2.1
  obtain ⟨kaLd, kaRd, -⟩ := hkd 𝕜 j
  have hk1 : IsRapidDecayAtZeroAndInfinity (fun u => kL u * ch x u) := (kd kL hkL).1 x
  have e0 : (fun u => kL u * ch x u / ch x u) = kL := by funext u; field_simp [c0 u]
  have fA : ∀ t, cvU μ (fun t => leftFactorKernel j t / ch x t) kL t = cvU μ (fun u => kL u * ch x u) (leftFactorKernel j) t / ch x t := by
    intro t
    rw [(hcv 𝕜 μ hμ.1 _ _ hk1 kaLd).2.2.2.2.1 x t, e0, (hcv 𝕜 μ hμ.1 _ _ hkL ((kd _ kaLd).2.1 x)).2.2.1]
  have fB : ∀ t, cvU μ kL (fun t => rightFactorKernel j t / ch x t) t = cvU μ (fun u => kL u * ch x u) (rightFactorKernel j) t / ch x t := by
    intro t
    rw [(hcv 𝕜 μ hμ.1 _ _ hk1 kaRd).2.2.2.2.1 x t, e0]
  have lg1 : LG (MonoidHom.id (GL (Fin 1) 𝕜)) (fun _ => (1 : ℂ)) :=
    ⟨0, fun _ => ⟨continuous_const, 1, fun _ _ _ _ => by simp⟩⟩
  have FE := hfc 𝕜 μ hμ 1 _ (MonoidHom.id (GL (Fin 1) 𝕜)) (fun _ => 1) _ _ _ lg1 hk1 kaLd kaRd (htk 𝕜 μ hμ j) b a₀ 1
  rw [glIntegral_fin_one_eq_unitsIntegral μ _ (fun t => a₀ (c t.val) * cvU μ (fun u => kL u * ch x u) (leftFactorKernel j) (b * t)),
    glIntegral_fin_one_eq_unitsIntegral μ _ (fun t => α t.val * cvU μ (fun u => kL u * ch x u) (rightFactorKernel j) (b / t) * md t.val)] at FE
  rotate_left
  · intro y
    have h : MatrixFourierTransform₂ μ a₀ y.val = α (dt y).val := by rw [TateRankOneMatrixForm.detUnit_fin_one_val]; exact tr _
    have e : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
    rw [h, e, Real.rpow_one]; beta_reduce; ring
  · intro y
    have : (y.val : Mx 1 𝕜) = c (dt y).val := by rw [TateRankOneMatrixForm.detUnit_fin_one_val]; exact (c_eq _).symm
    have e : (((1 : ℕ) : ℝ) - 1) / 2 = 0 := by norm_num
    rw [← this, e, Real.rpow_zero]; beta_reduce; simp
  have I := (IU_comp_inv hhu μ hμ.1 (fun t : 𝕜ˣ => (ch x b)⁻¹ * (a₀ (c t.val) * cvU μ (fun u => kL u * ch x u) (leftFactorKernel j) (b * t)))).1
  have o : ∀ (k k' : 𝕜ˣ → ℂ) (t : 𝕜ˣ), cvU μ k k' t = UnitsIntegral μ fun u => k u * k' (t / u) := fun _ _ _ => rfl
  calc _ = UnitsIntegral μ (fun u => (fun t : 𝕜ˣ => (ch x b)⁻¹ * (a₀ (c t.val) * cvU μ (fun u => kL u * ch x u) (leftFactorKernel j) (b * t))) u⁻¹) := by
        rw [o _ _ b]
        congr 1; funext u
        beta_reduce
        rw [fA, div_eq_mul_inv b u, cm]
        field_simp [c0 b, c0 u⁻¹]
    _ = _ := by
        rw [I, IU_const_mul, FE, ← IU_const_mul]
        rw [o _ _ b]
        congr 1; funext u
        beta_reduce
        rw [fB, div_eq_mul_inv b u, cm, ci]
        field_simp [c0 b, c0 u]

end GeneralLinearForms.Proofs₂.DescentLeftSide
