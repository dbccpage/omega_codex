import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.CompactSupportIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.FunctionalEquationKernels.CompactSupportZetaIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FourierTransform.Translation

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaIntegralNonvanishing
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas (exists_compactSupport_groupIntegral_ne_zero continuous_modulus_det_rpow md_pos)
open GeneralLinearForms.Proofs₂.FourierTransformTranslation (eL)
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (continuous_det_unit)

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

theorem nz (higi : ArchimedeanRankinSelberg.GroupIntegralTranslationInvariant) (μ : Measure 𝕜) [hμ : μ.IsAddHaarMeasure] (W : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W) (y₀ : GL (Fin n) 𝕜) (h0 : W y₀ ≠ 0) :
    ∃ Ψ : 𝓢(Mx n 𝕜, ℂ), Cpt Ψ ∧ GeneralLinearIntegral μ (fun y => Ψ y.val * W y) ≠ 0 := by
  obtain ⟨β, hβ, hne⟩ := exists_compactSupport_groupIntegral_ne_zero μ (fun y => W (y₀ * y)) (hW.comp (continuous_const.mul continuous_id)) (by simpa using h0)
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (eL y₀⁻¹) β, ⟨SchwartzMap.continuous _, ?_, ?_⟩, ?_⟩
  · exact hβ.2.1.comp_homeomorph (eL y₀⁻¹).toHomeomorph
  · have e : tsupport (⇑β ∘ (eL y₀⁻¹).toHomeomorph) = (eL y₀⁻¹).toHomeomorph ⁻¹' tsupport ⇑β := tsupport_comp_eq_preimage _ _
    intro x hx
    have hx' : (eL y₀⁻¹) x ∈ tsupport ⇑β := by
      have : x ∈ tsupport (⇑β ∘ (eL y₀⁻¹).toHomeomorph) := hx
      rw [e] at this; exact this
    have h2 : IsUnit (y₀⁻¹.val * of x) := hβ.2.2 hx'
    exact (Units.isUnit_units_mul y₀⁻¹ _).1 h2
  · have := (higi 𝕜 μ hμ n (fun y => β y.val * W (y₀ * y)) y₀⁻¹).1
    rw [← this] at hne
    convert hne using 3 with y
    rw [mul_inv_cancel_left]
    rfl

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.GroupIntegralTranslationInvariant → ZetaIntegralsNonvanishingTestFunction := by
  intro hch higi 𝕜 _ _ _ μ n w s hμ hw hne
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hne
  have hc := (hch 𝕜).2.2.2.1 ((0 : ℤ), s)
  have cch : Continuous fun y : GL (Fin n) 𝕜 => ch ((0 : ℤ), s) (dt y) := hc.1.comp continuous_det_unit
  have normCharacter₂ : ∀ t : 𝕜ˣ, ch ((0 : ℤ), s) t ≠ 0 := fun t => (hc.2.2 t t).2.1
  have nmd : ∀ (r : ℝ) (y : GL (Fin n) 𝕜), ((md (dt y).val ^ r : ℝ) : ℂ) ≠ 0 := fun r y =>
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (md_pos (dt y).ne_zero) r).ne'
  refine ⟨?_, ?_⟩
  · obtain ⟨Ψ, h1, h2⟩ := nz higi μ (fun y => w y * ch ((0 : ℤ), s) (dt y) * ((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ))
      ((hw.mul cch).mul (continuous_modulus_det_rpow _)) y₀ (mul_ne_zero (mul_ne_zero hy₀ (normCharacter₂ _)) (nmd _ _))
    refine ⟨Ψ, h1, ?_⟩
    unfold GodementJacquetIntegralLeft
    convert h2 using 3 with y
    simp only [MonoidHom.id_apply, one_mul, mul_assoc]
  · obtain ⟨Ψ, h1, h2⟩ := nz higi μ (fun y => w y⁻¹ / ch ((0 : ℤ), s) (dt y) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ))
      (((hw.comp continuous_inv).div cch fun y => normCharacter₂ _).mul (continuous_modulus_det_rpow _)) y₀⁻¹
      (mul_ne_zero (div_ne_zero (by rw [inv_inv]; exact hy₀) (normCharacter₂ _)) (nmd _ _))
    refine ⟨Ψ, h1, ?_⟩
    unfold GodementJacquetIntegralRight
    convert h2 using 3 with y
    simp only [MonoidHom.id_apply, one_mul, mul_assoc, mul_div_assoc]

end GeneralLinearForms.Proofs₂.LocalZetaIntegralNonvanishing
