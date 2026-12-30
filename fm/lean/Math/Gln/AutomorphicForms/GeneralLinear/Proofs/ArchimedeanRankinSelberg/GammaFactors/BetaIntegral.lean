import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.UnipotentConvergence

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorBetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanWhittakerIntegrals.St_sc → St_beta := by
  intro _ 𝕜 _ _ _ μ hμ c hc
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hbase : Integrable (fun x : 𝕜 => (1 + ‖x‖ ^ 2) ^ c) μ := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := 𝕜) (μ := μ) (r := -2 * c) (by
      show ((dd 𝕜 : ℕ) : ℝ) < -2 * c
      linarith)
    have e : -(-2 * c) / 2 = c := by ring
    rwa [e] at h
  have hpos : ∀ x : 𝕜, 0 < (1 + ‖x‖ ^ 2) ^ c := fun x => Real.rpow_pos_of_pos (by positivity) _
  have hK : 0 < ∫ x : 𝕜, (1 + ‖x‖ ^ 2) ^ c ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hbase]
    have : Function.support (fun x : 𝕜 => (1 + ‖x‖ ^ 2) ^ c) = Set.univ := by
      ext x; simp [(hpos x).ne']
    rw [this]
    exact isOpen_univ.measure_pos μ ⟨0, trivial⟩
  refine ⟨_, hK, fun A hA => ?_⟩
  set R : ℝ := Real.sqrt A with hR
  have hR0 : 0 < R := Real.sqrt_pos.mpr hA
  have hR2 : R ^ 2 = A := Real.sq_sqrt hA.le
  have hcomp : (fun x : 𝕜 => (A + ‖R • x‖ ^ 2) ^ c) = fun x => A ^ c * (1 + ‖x‖ ^ 2) ^ c := by
    funext x
    rw [norm_smul, Real.norm_of_nonneg hR0.le, mul_pow, hR2, ← Real.mul_rpow hA.le (by positivity)]
    congr 1; ring
  have hi : Integrable (fun x : 𝕜 => (A + ‖x‖ ^ 2) ^ c) μ := by
    rw [← integrable_comp_smul_iff μ (fun x : 𝕜 => (A + ‖x‖ ^ 2) ^ c) hR0.ne', hcomp]
    exact hbase.const_mul _
  refine ⟨hi, ?_⟩
  have h1 := Measure.integral_comp_smul μ (fun x : 𝕜 => (A + ‖x‖ ^ 2) ^ c) R
  rw [hcomp, integral_const_mul, smul_eq_mul, abs_of_pos (by positivity)] at h1
  have hRd : R ^ Module.finrank ℝ 𝕜 = A ^ ((dd 𝕜 : ℝ) / 2) := by
    rw [hR, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hA.le]
    congr 1
    show (1 : ℝ) / 2 * ((dd 𝕜 : ℕ) : ℝ) = _
    ring
  rw [hRd] at h1
  have hp : 0 < A ^ ((dd 𝕜 : ℝ) / 2) := Real.rpow_pos_of_pos hA _
  rw [Real.rpow_add hA]
  field_simp at h1
  linarith

end GeneralLinearForms.Proofs₂.GammaFactorBetaIntegral
