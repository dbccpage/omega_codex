import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GodementBound
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.BlockMeasures
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.CoefficientFubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelFubini

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilitySelfAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

theorem conj_groupIntegral {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] {n : ℕ} (μ : Measure 𝕜) (F : GL (Fin n) 𝕜 → ℂ) :
    conj (GeneralLinearIntegral μ F) = GeneralLinearIntegral μ fun x => conj (F x) := by
  unfold GeneralLinearIntegral
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  beta_reduce
  by_cases h : IsUnit (of X)
  · simp only [ex0, dif_pos h, map_div₀, map_pow, conj_ofReal]
  · simp only [ex0, dif_neg h, map_div₀, map_pow, conj_ofReal, map_zero]

theorem main : ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelsHeckeCharacters.St_sa2 → GeneralLinearForms.ArchimedeanRankinSelberg.GroupIntegralTranslationInvariant → GroupIntegralInversionInvariant → BumpOperatorSymmetric := by
  intro slz sa2 _ integral_inv₂ k _ _ _ _ 𝕜 _ _ _ μ ι _ A n M u i β hμ hn hβ φ ψ hφ hψ
  have := hμ
  have : IsFiniteMeasure (mu0 k n) := (slz k n hn).1
  set b : GL (Fin n) 𝕜 → ℂ := fun x => (β x.val : ℂ) with hb
  have hbc : Continuous b := hβ.1.1.comp (Units.continuous_val (M := Matrix (Fin n) (Fin n) 𝕜))
  have hbi : IGc μ b := by
    have := GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.integrableGL_compactSupport_mul μ (fun x => (β x : ℂ)) hβ.1 (fun _ => 1) continuous_const
    simpa using this
  have hj := GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding (n := n) A i
  obtain ⟨Cφ, hCφ⟩ : ∃ C, ∀ g, ‖φ g‖ ≤ C := ⟨‖φ‖, φ.norm_coe_le_norm⟩
  obtain ⟨Cψ, hCψ⟩ : ∃ C, ∀ g, ‖ψ g‖ ≤ C := ⟨‖ψ‖, ψ.norm_coe_le_norm⟩
  have hC0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 1)
  have hm : Continuous fun p : G k n × GL (Fin n) 𝕜 => p.1 * jA A i p.2 := continuous_fst.mul (hj.comp continuous_snd)
  have L : ∫ g, cJ μ A i b φ g * conj (ψ g) ∂mu0 k n = GeneralLinearIntegral μ fun x => b x * ∫ g, φ (g * jA A i x) * conj (ψ g) ∂mu0 k n := by
    rw [GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.fubini_bounded_coefficient μ (mu0 k n) b hbc hbi (fun p => φ (p.1 * jA A i p.2) * conj (ψ p.1))
      ((φ.continuous.comp hm).mul (continuous_conj.comp (ψ.continuous.comp continuous_fst))) (Cφ * Cψ)
      (fun p => by rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul (hCφ _) (hCψ _) (norm_nonneg _) hC0)]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [cJ]
    rw [← GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.group_integral_mul_const]
    congr 1; funext x; ring
  have R : ∫ g, φ g * conj (cJ μ A i b ψ g) ∂mu0 k n = GeneralLinearIntegral μ fun x => b x * ∫ g, φ g * conj (ψ (g * jA A i x)) ∂mu0 k n := by
    rw [GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.fubini_bounded_coefficient μ (mu0 k n) b hbc hbi (fun p => φ p.1 * conj (ψ (p.1 * jA A i p.2)))
      ((φ.continuous.comp continuous_fst).mul (continuous_conj.comp (ψ.continuous.comp hm))) (Cφ * Cψ)
      (fun p => by rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul (hCφ _) (hCψ _) (norm_nonneg _) hC0)]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [cJ]
    rw [conj_groupIntegral, mul_comm, ← GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.group_integral_mul_const]
    congr 1; funext x
    simp only [hb, map_mul, conj_ofReal]; ring
  have T : ∀ x, ∫ g, φ (g * jA A i x) * conj (ψ g) ∂mu0 k n = ∫ g, φ g * conj (ψ (g * jA A i x⁻¹)) ∂mu0 k n := by
    intro x
    set F : G k n → ℂ := fun g => φ (g * jA A i x) * conj (ψ g) with hF
    have hFc : Continuous F := (φ.continuous.comp (continuous_id.mul continuous_const)).mul (continuous_conj.comp ψ.continuous)
    have hFi : Integrable F (mu0 k n) := by
      refine Integrable.of_bound hFc.aestronglyMeasurable (Cφ * Cψ) (Eventually.of_forall fun g => ?_)
      rw [hF]; beta_reduce
      rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul (hCφ _) (hCψ _) (norm_nonneg _) hC0
    have hq : IsInvariantRationalUnipotentFromRow n F := fun γ g h => by
      simp only [hF]; rw [mul_assoc, hφ.1.1 γ _ h, hψ.1.1 γ _ h]
    have hz : IsPositiveScalarInvariant F := fun t g => by
      simp only [hF]; rw [mul_assoc, hφ.2.2, hψ.2.2, map_mul (starRingEnd ℂ)]
      have : exp (-(u * t) * I) * conj (exp (-(u * t) * I)) = 1 := by
        rw [← Complex.exp_conj, ← Complex.exp_add]
        simp
      linear_combination (φ (g * jA A i x) * conj (ψ g)) * this
    have h := (sa2 k n F (BoundedContinuousFunction.const _ 1) hn hFc hq hz hFi (fun _ _ _ => rfl) (fun _ _ => rfl)).1 (jA A i x⁻¹)
    simp only [BoundedContinuousFunction.const_apply, mul_one] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [hF]
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  rw [L, R, ← (integral_inv₂ 𝕜 μ n (fun x => b x * ∫ g, φ g * conj (ψ (g * jA A i x)) ∂mu0 k n) hμ).1]
  congr 1; funext x
  rw [T x]
  simp only [hb]
  rw [hβ.2.2.2.2 x]

end GeneralLinearForms.Proofs₂.AdmissibilitySelfAdjoint
