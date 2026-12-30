import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.TateFunctionalEquation

open Filter Complex MeasureTheory Set
open scoped Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaussianFourierTransform
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem vol_ex (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (b : ℂ) (hb : 0 < b.re) (c : ℂ) :
    ∃ ν : Measure 𝕜, ν.IsAddHaarMeasure ∧ ∃ K : ℂ, ∀ w : 𝕜,
      ∫ v : 𝕜, cexp (-b * ‖v‖ ^ 2 + c * (RCLike.re (v * w) : ℝ)) ∂ν = K * cexp (c ^ 2 * ‖w‖ ^ 2 / (4 * b)) := by
  have hP : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  let _ : InnerProductSpace ℝ 𝕜 := InnerProductSpace.rclikeToReal 𝕜 𝕜
  have : FiniteDimensional ℝ 𝕜 := FiniteDimensional.of_locallyCompactSpace ℝ
  refine ⟨volume, inferInstance, (Real.pi / b) ^ (Module.finrank ℝ 𝕜 / 2 : ℂ), fun w => ?_⟩
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := 𝕜) hb c (conj w)
  rw [RCLike.norm_conj] at h
  rw [← h]
  congr 1
  ext v
  have : inner ℝ (conj w) v = RCLike.re (v * w) := by
    rw [real_inner_eq_re_inner 𝕜, RCLike.inner_apply]; simp
  rw [this]

theorem base (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hμ : IsSelfDualMeasure μ) (y : 𝕜) :
    ∫ x : 𝕜, cexp (-(Real.pi * dd 𝕜 : ℂ) * ‖x‖ ^ 2 + (2 * Real.pi * I * dd 𝕜) * (RCLike.re (x * y) : ℝ)) ∂μ
      = cexp (-(Real.pi * dd 𝕜 : ℂ) * ‖y‖ ^ 2) := by
  have hd : 0 < dd 𝕜 := Module.finrank_pos
  have hd' : (dd 𝕜 : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨ν, hν, K, hK⟩ := vol_ex 𝕜 (Real.pi * dd 𝕜 : ℂ) (by
    have : (Real.pi * dd 𝕜 : ℂ) = ((Real.pi * dd 𝕜 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_re]; have := Real.pi_pos; positivity) (2 * Real.pi * I * dd 𝕜)
  have := hμ.1
  have hP : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have e := Measure.isAddLeftInvariant_eq_smul μ ν
  set a := Measure.addHaarScalarFactor μ ν
  have h1 : ∀ w : 𝕜, ∫ x : 𝕜, cexp (-(Real.pi * dd 𝕜 : ℂ) * ‖x‖ ^ 2 + (2 * Real.pi * I * dd 𝕜) * (RCLike.re (x * w) : ℝ)) ∂μ
      = (a : ℝ) • (K * cexp ((2 * Real.pi * I * dd 𝕜) ^ 2 * ‖w‖ ^ 2 / (4 * (Real.pi * dd 𝕜 : ℂ)))) := by
    intro w
    rw [← hK w, e, integral_smul_nnreal_measure]; rfl
  have h0 : ((a : ℝ) : ℂ) * K = 1 := by
    have h2 := h1 0
    have h3 := hμ.2
    have h4 : ∫ x : 𝕜, cexp (-(Real.pi * dd 𝕜 : ℂ) * ‖x‖ ^ 2 + (2 * Real.pi * I * dd 𝕜) * (RCLike.re (x * 0) : ℝ)) ∂μ
        = ((∫ x : 𝕜, Real.exp (-Real.pi * dd 𝕜 * ‖x‖ ^ 2) ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1; ext x; simp
    rw [h4, h3] at h2
    simpa using h2.symm
  rw [h1 y, real_smul, ← mul_assoc, h0, one_mul]
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  rw [I_sq]; ring

end GeneralLinearForms.Proofs₂.GaussianFourierTransform
