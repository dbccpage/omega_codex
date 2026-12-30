import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IwasawaIntegrationMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelIntegration.Support

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [MeasurableSpace K] [BorelSpace K] [ProperSpace K] {n : ℕ}

theorem scal_right (p : GL (Fin n) K) (h : IsUpperTriangularMatrix₂ p.val) :
    ENNReal.ofReal ‖(LinearMap.toMatrix' (trG (1 : Matrix (Fin n) (Fin n) K) p.val)).det‖⁻¹ *
      ENNReal.ofReal (∏ i : Fin n, ‖(1 : Matrix (Fin n) (Fin n) K) i i * p.inv i i‖ ^ i.val) ≠ 0 ∧
    ENNReal.ofReal ‖(LinearMap.toMatrix' (trG (1 : Matrix (Fin n) (Fin n) K) p.val)).det‖⁻¹ *
      ENNReal.ofReal (∏ i : Fin n, ‖(1 : Matrix (Fin n) (Fin n) K) i i * p.inv i i‖ ^ i.val) ≠ ⊤ := by
  refine ⟨mul_ne_zero (ENNReal.ofReal_pos.2 (inv_pos.2 (norm_pos_iff.2
      (det_ne isUpperTriangularMatrix_one h isUpperTriangularMatrix_one (isUpperTriangularMatrix_inv p h) (mul_one 1) (mul_one 1) p.val_inv p.inv_val)))).ne'
    (ENNReal.ofReal_pos.2 (Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.2 ?_) _)).ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  rw [one_apply_eq, one_mul]
  exact left_ne_zero_of_mul_eq_one (inv_diag p h i)

theorem measurable_matrix_mul_unit : Measurable (fun x : Mx n K × GL (Fin n) K => of.symm (of x.1 * x.2.val)) := by
  refine measurable_pi_lambda fun a => measurable_pi_lambda fun c => ?_
  show Measurable fun x : Mx n K × GL (Fin n) K => ∑ d, x.1 a d * x.2.val d c
  refine Finset.measurable_sum _ fun d _ => Measurable.mul ?_ ?_
  · have h1 : Continuous fun m : Mx n K => m a d := by fun_prop
    exact h1.measurable.comp measurable_fst
  · have : Continuous fun g : GL (Fin n) K => g.val d c := by
      have h0 : Continuous fun g : GL (Fin n) K => (g.val : Matrix (Fin n) (Fin n) K) := Units.continuous_val
      exact (continuous_apply c).comp ((continuous_apply d).comp h0)
    exact this.measurable.comp measurable_snd
end

theorem main : ReductionTheory.St_mat → St_lin → MatrixIwasawaMeasureFormula → BorelIwasawaIntegration := by
  intro _ hlin hpkm K _ _ _ _ μ Kp Ts hL n
  refine ⟨fun y t hy ht => part1 hlin K μ Kp Ts hL n y t hy ht, fun ν hν => ?_⟩
  haveI := lam_fin (n := n) hL
  haveI := isLocallyFiniteMeasure_triangular_withDensity (n := n) hL
  haveI := hν.prob
  obtain ⟨c, hc, he⟩ := hpkm K μ Kp Ts hL n ν (BorelSubgroup₄ n K) (((Measure.pi fun _ : Tri n => μ).withDensity BorelDiagonalWeight).map Tm) hν
    (lam_ne hL) (fun y t hy => fun d c h => u_low y t hy h) (lam_ae hL) (fun p hp => by
      have hp' : IsUpperTriangularMatrix₂ p.val := hp
      constructor
      · have := lam_map hp' isUpperTriangularMatrix_one (isUpperTriangularMatrix_inv p hp') isUpperTriangularMatrix_one p.inv_val p.val_inv (mul_one 1) (mul_one 1) hlin μ Kp Ts hL
        rw [scal_left p hp'] at this
        convert this using 3
        funext x; rw [Matrix.mul_one]
      · refine ⟨_, (scal_right p hp').1, (scal_right p hp').2, ?_⟩
        have := lam_map isUpperTriangularMatrix_one hp' isUpperTriangularMatrix_one (isUpperTriangularMatrix_inv p hp') (mul_one 1) (mul_one 1) p.val_inv p.inv_val hlin μ Kp Ts hL
        convert this using 3
        funext x; rw [Matrix.one_mul])
  refine ⟨c, hc, ?_⟩
  rw [← he]
  have hprod : (((Measure.pi fun _ : Tri n => μ).withDensity BorelDiagonalWeight).map Tm).prod ν =
      (((Measure.pi fun _ : Tri n => μ).withDensity BorelDiagonalWeight).prod ν).map (Prod.map Tm id) := by
    rw [← Measure.map_prod_map _ _ continuous_triangularToMatrix.measurable measurable_id, Measure.map_id]
  rw [hprod, Measure.map_map measurable_matrix_mul_unit (continuous_triangularToMatrix.measurable.prodMap measurable_id)]
  rfl

end GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
