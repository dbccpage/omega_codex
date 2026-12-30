import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.HolomorphyHalfPlanes
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerFunctions.Dual
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.SchwartzIntegrability

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetDualIntegral₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.TransposeInverseDuality GeneralLinearForms.Proofs₂.LongWeylElement GeneralLinearForms.Proofs₂.HaarGroupIntegrability

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def trL (n : ℕ) (𝕜 : Type) [RCLike 𝕜] : Mx n 𝕜 ≃ₗ[ℝ] Mx n 𝕜 where
  toFun x := fun a b => x b a
  invFun x := fun a b => x b a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem abs_det_transposeMap_eq_one : |LinearMap.det (trL n 𝕜 : Mx n 𝕜 →ₗ[ℝ] Mx n 𝕜)| = 1 := by
  have h : (trL n 𝕜 : Mx n 𝕜 →ₗ[ℝ] Mx n 𝕜) * (trL n 𝕜 : Mx n 𝕜 →ₗ[ℝ] Mx n 𝕜) = 1 := by
    ext x; rfl
  have h2 := congrArg LinearMap.det h
  rw [map_mul, map_one] at h2
  have h3 : |LinearMap.det (trL n 𝕜 : Mx n 𝕜 →ₗ[ℝ] Mx n 𝕜)| * |LinearMap.det (trL n 𝕜 : Mx n 𝕜 →ₗ[ℝ] Mx n 𝕜)| = 1 := by
    rw [← abs_mul, h2, abs_one]
  nlinarith [abs_nonneg (LinearMap.det (trL n 𝕜 : Mx n 𝕜 →ₗ[ℝ] Mx n 𝕜))]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem map_transposeMap_matrixMeasure (μ : Measure 𝕜) [μ.IsAddHaarMeasure] : (muM μ n n).map (trL n 𝕜) = muM μ n n := by
  have := haar (n := n) μ
  have h0 : LinearMap.det (trL n 𝕜 : Mx n 𝕜 →ₗ[ℝ] Mx n 𝕜) ≠ 0 := fun h => by
    have := abs_det_transposeMap_eq_one (n := n) (𝕜 := 𝕜); rw [h] at this; simp at this
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (muM μ n n) h0
  rw [abs_inv, abs_det_transposeMap_eq_one] at h
  simpa using h

theorem IG_comp_transposeInv_inv (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (F : GL (Fin n) 𝕜 → ℂ) : GeneralLinearIntegral μ (fun y => F (transposeInverse₃ y)⁻¹) = GeneralLinearIntegral μ F := by
  unfold GeneralLinearIntegral
  have hme : MeasurableEmbedding (trL n 𝕜 : Mx n 𝕜 → Mx n 𝕜) := (trL n 𝕜).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  conv_rhs => rw [← map_transposeMap_matrixMeasure μ, hme.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have ed : (of (trL n 𝕜 X)).det = (of X).det := det_transpose (of X)
  simp only [ed]
  congr 1
  have et : of (trL n 𝕜 X) = (of X)ᵀ := rfl
  unfold ex0
  by_cases h : IsUnit (of X)
  · have h' : IsUnit (of (trL n 𝕜 X)) := by rw [et]; exact (isUnit_transpose _).2 h
    rw [dif_pos h, dif_pos h']
    show F (transposeInverse₃ h.unit)⁻¹ = F h'.unit
    congr 1
    exact Units.ext rfl
  · have h' : ¬ IsUnit (of (trL n 𝕜 X)) := by rw [et]; exact fun c => h ((isUnit_transpose _).1 c)
    rw [dif_neg h, dif_neg h']

end GeneralLinearForms.Proofs₂.GodementJacquetDualIntegral₂
