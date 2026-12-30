import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.WhittakerFunctional.IntegrandContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates (rowReplacedIdentity₂ inverseRowEntry e0 NonzeroCoordinateSet isOpen_nonzeroCoordinateSet)

section
variable {n l : ℕ}

theorem mulVec_le (M : Matrix (Fin l) (Fin l) ℝ) (C : ℝ) (hC : 0 ≤ C) (hM : ∀ a b, ‖M a b‖ ≤ C) (y : Fin l → ℝ) :
    ‖M *ᵥ y‖ ≤ l * C * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun a => ?_)
  simp only [mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ b, ‖M a b * y b‖ ≤ ∑ _b : Fin l, C * ‖y‖ := by
        refine Finset.sum_le_sum (fun b _ => ?_)
        rw [norm_mul]; exact mul_le_mul (hM a b) (norm_le_pi_norm y b) (norm_nonneg _) hC
    _ = l * C * ‖y‖ := by simp; ring

theorem cv (d : GL (Fin l) ℝ) (g : (Fin l → ℝ) → ℂ) :
    ∫ x, g (d.val *ᵥ x) = ((|d.val.det|⁻¹ : ℝ) : ℂ) * ∫ z, g z := by
  let e : (Fin l → ℝ) ≃ₗ[ℝ] (Fin l → ℝ) := Matrix.toLinearEquiv' d.val d.invertible
  have hd0 : d.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp d.isUnit).ne_zero
  have hdet : LinearMap.det (e : (Fin l → ℝ) →ₗ[ℝ] (Fin l → ℝ)) ≠ 0 := by
    rw [show (e : (Fin l → ℝ) →ₗ[ℝ] (Fin l → ℝ)) = Matrix.toLin' d.val from rfl, LinearMap.det_toLin']; exact hd0
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Fin l → ℝ))) hdet
  let E : (Fin l → ℝ) ≃ᵐ (Fin l → ℝ) := (e.toContinuousLinearEquiv.toHomeomorph).toMeasurableEquiv
  have h1 : ∫ x, g (d.val *ᵥ x) = ∫ z, g z ∂(Measure.map E volume) := (integral_map_equiv E g).symm
  have h2 : (⇑E) = ⇑(e : (Fin l → ℝ) →ₗ[ℝ] (Fin l → ℝ)) := rfl
  rw [h1, h2, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul,
    show (e : (Fin l → ℝ) →ₗ[ℝ] (Fin l → ℝ)) = Matrix.toLin' d.val from rfl, LinearMap.det_toLin', abs_inv]

end
end GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
