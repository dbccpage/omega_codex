import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.TestFunctions.BallTransform
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.BallIndicator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.MatrixZetaSizeBound GeneralLinearForms.Proofs₂.MatrixZetaFourierTransform

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem bl_norm_eq_Bl (v : Pl k) (t : v.adicCompletion k) (x₀ : Mx n (v.adicCompletion k)) : bl x₀ ‖t‖ = BallIndicator v t x₀ := by
  funext x
  unfold bl BallIndicator
  congr 1
  rw [GeneralLinearForms.Proofs₂.LocalFourierIndicator.nle _ (norm_nonneg t)]
  rfl

theorem integrable_bl_and_Fv_bl_eq_Fl (hb : St_bas) (hp : St_psi) (lcF : GodementJacquet.AdicCompletionProperMeasure) (v : Pl k) (μ : Measure (v.adicCompletion k)) [hμ : μ.IsAddHaarMeasure] {D : (Ad k)ˣ}
    (hD : IsDif D) {t : v.adicCompletion k} (ht : t ≠ 0) (x₀ : Mx n (v.adicCompletion k)) :
    0 < (μ {x | ‖x‖ ≤ 1}).toReal ∧ Integrable (bl x₀ ‖t‖) (muM μ n n) ∧ LocalMatrixFourierTransform₂ v μ (bl x₀ ‖t‖) = BallIndicatorTransform₂ v D x₀ t (μ {x | ‖x‖ ≤ 1}).toReal := by
  have h := fun y => GeneralLinearForms.Proofs₂.LocalFourierIndicator.main hb hp lcF k v n μ D t x₀ y hμ hD ht
  rw [bl_norm_eq_Bl]
  refine ⟨(h 0).1, (h 0).2.1, ?_⟩
  funext y
  rw [(h y).2.2]
  unfold BallIndicatorTransform₂
  have : (∀ a b, ‖t * y a b‖ ≤ ‖pv v D.val‖) ↔ ∀ a b, ‖t * pv v (D⁻¹).val * y a b‖ ≤ 1 := by
    refine forall_congr' fun a => forall_congr' fun b => ?_
    rw [mul_right_comm, norm_mul _ (pv v (D⁻¹).val), (norm_component_idele_pos_and_inv v D).2, ← div_eq_mul_inv, div_le_one (norm_component_idele_pos_and_inv v D).1]
  simp only [this]
  split_ifs
  · ring
  · simp

end GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
