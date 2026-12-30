import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothVectorIntegrals.ConvolutionVector

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionIntegralMembership
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ι : Type} [Fintype ι] {n : ℕ}
  (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (A : UniformInfinitePlaces k 𝕜 ι) (i : ι)

theorem int_mem {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {Y : Type} [MeasurableSpace Y] {m : Measure Y} (S : Submodule ℂ V) (hS : IsClosed (S : Set V))
    {f : Y → V} (h : ∀ y, f y ∈ S) : ∫ y, f y ∂m ∈ S := by
  have := hS.completeSpace_coe
  exact (show ∫ y, f y ∂m = _ from S.subtypeₗᵢ.integral_comp_comm (μ := m) fun y => ⟨f y, h y⟩) ▸ Subtype.prop _

theorem L1 [IsFiniteMeasure (mu0 k n)] {F : GL (Fin n) 𝕜 → ℂ} (hFc : Continuous F) (hFi : IGc μ F) (v : AdelicBoundedContinuous k n) {w : G k n → ℂ} (hw : Continuous w) {C : ℝ} (hC : ∀ g, ‖w g‖ ≤ C) :
    ip (cJ μ A i F v) w = GeneralLinearIntegral μ fun x => F x * ip (fun g => v (g * jA A i x)) w := by
  unfold ip cJ
  rw [GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.fubini_bounded_coefficient μ (mu0 k n) F hFc hFi (fun p => v (p.1 * jA A i p.2) * conj (w p.1))
    ((v.continuous.comp (continuous_fst.mul ((GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding A i).comp continuous_snd))).mul (continuous_star.comp (hw.comp continuous_fst)))
    (‖v‖ * C) (fun p => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (v.norm_coe_le_norm _) (hC _) (norm_nonneg _) (norm_nonneg _))]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  beta_reduce
  rw [← GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.group_integral_mul_const]
  congr 1
  funext x
  ring

theorem L2 [IsFiniteMeasure (mu0 k n)] (ν : Measure (GL (Fin n) 𝕜)) [ν.IsInvInvariant] (hν : ∀ F : GL (Fin n) 𝕜 → ℂ, GeneralLinearIntegral μ F = ∫ x, F x ∂ν)
    {F : GL (Fin n) 𝕜 → ℂ} (hFc : Continuous F) (hFi : IGc μ F) (v : AdelicBoundedContinuous k n) {w : G k n → ℂ} (hw : Continuous w) {C : ℝ} (hC : ∀ g, ‖w g‖ ≤ C) :
    ip (v : G k n → ℂ) (cJ μ A i (fun x => conj (F x⁻¹)) w) = GeneralLinearIntegral μ fun x => F x * ip (v : G k n → ℂ) (fun g => w (g * (jA A i x)⁻¹)) := by
  unfold ip cJ
  rw [GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.fubini_bounded_coefficient μ (mu0 k n) F hFc hFi (fun p => v p.1 * conj (w (p.1 * (jA A i p.2)⁻¹)))
    ((v.continuous.comp continuous_fst).mul (continuous_star.comp (hw.comp (continuous_fst.mul ((GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding A i).comp continuous_snd).inv))))
    (‖v‖ * C) (fun p => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (v.norm_coe_le_norm _) (hC _) (norm_nonneg _) (norm_nonneg _))]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  beta_reduce
  rw [hν, hν, ← integral_conj, ← integral_const_mul, ← integral_inv_eq_self (fun x => F x * (v g * conj (w (g * (jA A i x)⁻¹)))) ν]
  congr 1
  funext x
  simp only [map_mul, map_inv, inv_inv, RCLike.conj_conj]
  ring

end GeneralLinearForms.Proofs₂.ConvolutionIntegralMembership
