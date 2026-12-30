import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.KernelsOnClasses
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.SelfAdjoint

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.AdmissibilitySelfAdjoint

theorem main : ConverseTheoremPreliminaries.SliceMeasureIntegration → ClassAdmissibility.ClassInnerProductProperties → GroupIntegralInversionInvariant → KernelOperatorAdjointOnClass := by
  intro slz ipT integral_inv₂ k _ _ _ _ 𝕜 _ _ _ μ ι _ A f i F hμ hF φ ψ hφ hψ
  have := hμ
  have : IsFiniteMeasure (mu0 k f.n) := (slz k f.n f.pos).1
  have hFc : Continuous F := hF.1
  have hFi : IGc μ F := by simpa using hF.2 0
  have hGc : Continuous fun x : GL (Fin f.n) 𝕜 => F x⁻¹ := hFc.comp continuous_inv
  have hGi : IGc μ fun x : GL (Fin f.n) 𝕜 => F x⁻¹ := (integral_inv₂ 𝕜 μ f.n F hμ).2.2 hFi
  have hj := GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding (n := f.n) A i
  obtain ⟨cφ, -⟩ := id hφ
  obtain ⟨cψ, -⟩ := id hψ
  obtain ⟨Cφ, hCφ⟩ := cφ.bdd
  obtain ⟨Cψ, hCψ⟩ := cψ.bdd
  have hC0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 1)
  have hm : Continuous fun p : G k f.n × GL (Fin f.n) 𝕜 => p.1 * jA A i p.2 := continuous_fst.mul (hj.comp continuous_snd)
  have L : ip (cJ μ A i F φ) ψ = GeneralLinearIntegral μ fun x => F x * ∫ g, φ (g * jA A i x) * conj (ψ g) ∂mu0 k f.n := by
    rw [GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.fubini_bounded_coefficient μ (mu0 k f.n) F hFc hFi (fun p => φ (p.1 * jA A i p.2) * conj (ψ p.1))
      ((cφ.cont.comp hm).mul (continuous_conj.comp (cψ.cont.comp continuous_fst))) (Cφ * Cψ)
      (fun p => by rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul (hCφ _) (hCψ _) (norm_nonneg _) hC0)]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [cJ]
    rw [← GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.group_integral_mul_const]
    congr 1; funext x; ring
  have R : ip φ (cJ μ A i (fun x => conj (F x⁻¹)) ψ) =
      GeneralLinearIntegral μ fun x => F x⁻¹ * ∫ g, φ g * conj (ψ (g * jA A i x)) ∂mu0 k f.n := by
    rw [GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.fubini_bounded_coefficient μ (mu0 k f.n) (fun x => F x⁻¹) hGc hGi (fun p => φ p.1 * conj (ψ (p.1 * jA A i p.2)))
      ((cφ.cont.comp continuous_fst).mul (continuous_conj.comp (cψ.cont.comp hm))) (Cφ * Cψ)
      (fun p => by rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul (hCφ _) (hCψ _) (norm_nonneg _) hC0)]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [cJ]
    rw [conj_groupIntegral, mul_comm, ← GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.group_integral_mul_const]
    congr 1; funext x
    simp only [map_mul, Complex.conj_conj]; ring
  have T : ∀ x, ∫ g, φ (g * jA A i x) * conj (ψ g) ∂mu0 k f.n = ∫ g, φ g * conj (ψ (g * jA A i x⁻¹)) ∂mu0 k f.n := by
    intro x
    have := (ipT k f φ ψ hφ hψ).2.1 (jA A i x)
    rw [← map_inv] at this
    exact this
  rw [L, R, ← (integral_inv₂ 𝕜 μ f.n (fun x => F x⁻¹ * ∫ g, φ g * conj (ψ (g * jA A i x)) ∂mu0 k f.n) hμ).1]
  congr 1; funext x
  rw [T x, inv_inv]

end GeneralLinearForms.Proofs₂.AdmissibilityAdjoint
