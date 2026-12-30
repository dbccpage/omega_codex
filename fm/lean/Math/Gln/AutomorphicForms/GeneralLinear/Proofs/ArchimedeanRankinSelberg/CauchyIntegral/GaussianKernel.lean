import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.EntireFunction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaussianKernelIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open Set

variable {𝕜 : Type} [RCLike 𝕜]

theorem modulus_unit_pos (t : 𝕜ˣ) : 0 < md t.val := by
  unfold md; exact pow_pos (norm_pos_iff.mpr t.ne_zero) _

def kg (t : 𝕜ˣ) : ℂ := Complex.exp (-((Real.log (md t.val) : ℝ) : ℂ) ^ 2)

theorem clog : Continuous fun t : 𝕜ˣ => Real.log (md t.val) := by
  have h1 : Continuous fun t : 𝕜ˣ => md t.val := by unfold md; exact (Units.continuous_val.norm).pow _
  exact h1.log fun t => (modulus_unit_pos t).ne'

theorem kernelCondition_gaussian : IsRapidDecayAtZeroAndInfinity (kg : 𝕜ˣ → ℂ) := by
  refine ⟨?_, fun σ => ⟨Real.exp (σ ^ 2 / 4), fun t => ?_⟩⟩
  · unfold kg
    exact (((Complex.continuous_ofReal.comp clog).pow 2).neg).cexp
  · unfold kg
    rw [Complex.norm_exp, Real.rpow_def_of_pos (modulus_unit_pos t), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    set u := Real.log (md t.val)
    have : (-((u : ℝ) : ℂ) ^ 2).re = -u ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.ofReal_re]
    rw [this]
    nlinarith [sq_nonneg (u + σ / 2)]

theorem gint (s : ℂ) : ∫ r in Ioi (0 : ℝ), Complex.exp (-((Real.log r : ℝ) : ℂ) ^ 2 - s * Real.log r) / r = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (s ^ 2 / 4) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun r : ℝ => Complex.exp (-((Real.log r : ℝ) : ℂ) ^ 2 - s * Real.log r) / r)
  rw [image_univ, Real.range_exp] at h
  rw [h, setIntegral_univ]
  have q := integral_cexp_quadratic (b := -1) (by simp) (-s) 0
  have e : (fun x : ℝ => |Real.exp x| • (Complex.exp (-((Real.log (Real.exp x) : ℝ) : ℂ) ^ 2 - s * Real.log (Real.exp x)) / (Real.exp x : ℝ))) = fun x : ℝ => Complex.exp (-1 * (x : ℂ) ^ 2 + -s * x + 0) := by
    funext x
    rw [Real.log_exp, abs_of_pos (Real.exp_pos x), Complex.real_smul]
    have : ((Real.exp x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos x).ne'
    field_simp
    congr 1; ring
  rw [e, q]
  congr 1
  · congr 1; simp
  · congr 1; ring

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.St_pol → ArchimedeanWhittakerIntegrals.UnitsConvolutionRules → ExistsGaussianMellinKernel := by
  intro _ polarization_condition hcv 𝕜 _ _ _ μ hμ
  obtain ⟨c₀, hc₀, hP⟩ := polarization_condition 𝕜 μ hμ
  have hpi : (Real.pi : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact (by exact_mod_cast Real.pi_ne_zero : (Real.pi : ℂ) ≠ 0) h.1
  have hM : ∀ s : ℂ, UnitsMellinTransform μ (kg : 𝕜ˣ → ℂ) (0, s) = (c₀ * (Real.pi : ℂ) ^ (1 / 2 : ℂ)) * Complex.exp (s ^ 2 / 4) := by
    intro s
    have h1 := (hP 0 fun r : ℝ => Complex.exp (-((Real.log r : ℝ) : ℂ) ^ 2 - s * Real.log r)).1
    have hw : wt 𝕜 0 = 0 := by unfold wt; split_ifs <;> simp
    rw [if_pos hw, gint] at h1
    unfold UnitsMellinTransform
    have e : (fun t : 𝕜ˣ => kg t / ArchimedeanWhittaker.ch (0, s) t) = fun t => ArchimedeanWhittaker.ch (0, 0) t * Complex.exp (-((Real.log (md t.val) : ℝ) : ℂ) ^ 2 - s * Real.log (md t.val)) := by
      funext t
      simp only [kg, ArchimedeanWhittaker.ch, zpow_zero, one_mul, zero_mul, Complex.exp_zero]
      rw [Complex.exp_sub]
    rw [e, h1]; ring
  refine ⟨kg, c₀ * (Real.pi : ℂ) ^ (1 / 2 : ℂ), kernelCondition_gaussian, mul_ne_zero (by exact_mod_cast hc₀.ne') hpi, fun r s => ?_⟩
  rw [List.ofFn_const]
  have key : ∀ r : ℕ, IsRapidDecayAtZeroAndInfinity (cvF μ (List.replicate (r + 1) (kg : 𝕜ˣ → ℂ))) ∧ ∀ s, UnitsMellinTransform μ (cvF μ (List.replicate (r + 1) (kg : 𝕜ˣ → ℂ))) (0, s) = (c₀ * (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (s ^ 2 / 4)) ^ (r + 1) := by
    intro r
    induction r with
    | zero => exact ⟨kernelCondition_gaussian, fun s => by simpa [cvF] using hM s⟩
    | succ r ih =>
      have e : cvF μ (List.replicate (r + 1 + 1) (kg : 𝕜ˣ → ℂ)) = cvU μ kg (cvF μ (List.replicate (r + 1) kg)) := rfl
      have C := hcv 𝕜 μ hμ kg _ kernelCondition_gaussian ih.1
      rw [e]
      exact ⟨C.2.1, fun s => by rw [C.2.2.2.1, hM, ih.2, pow_succ _ (r + 1)]; ring⟩
  exact (key r).2 s

end GeneralLinearForms.Proofs₂.GaussianKernelIntegral
