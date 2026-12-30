import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelIntegration.RightMultiplicationDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {ι : Type} [Fintype ι] [DecidableEq ι]

def mvE (A : Matrix ι ι K) (h : A.det ≠ 0) : (ι → K) ≃ᵐ (ι → K) where
  toFun b := A *ᵥ b
  invFun b := A⁻¹ *ᵥ b
  left_inv b := by
    show A⁻¹ *ᵥ (A *ᵥ b) = b
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), one_mulVec]
  right_inv b := by
    show A *ᵥ (A⁻¹ *ᵥ b) = b
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), one_mulVec]
  measurable_toFun := (continuous_const.matrix_mulVec continuous_id).measurable
  measurable_invFun := (continuous_const.matrix_mulVec continuous_id).measurable

theorem mulVecEquiv_apply₃ (A : Matrix ι ι K) (h : A.det ≠ 0) (b : ι → K) : mvE A h b = A *ᵥ b := rfl
end

theorem mvE_pres (hlin : St_lin) (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) Kp Ts (hL : Lc μ Kp Ts) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) (hn : ‖A.det‖ = 1)
    (hdet : A.det ≠ 0) : MeasurePreserving (mvE A hdet) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  refine ⟨(mvE A hdet).measurable, ?_⟩
  have key : ∀ (inst : DecidableEq ι), ‖@Matrix.det ι inst _ _ _ A‖ = 1 := fun inst => by convert hn
  have key0 : ∀ (inst : DecidableEq ι), @Matrix.det ι inst _ _ _ A ≠ 0 := fun inst h0 => by
    have := key inst; rw [h0, norm_zero] at this; exact zero_ne_one this
  have h1 := (hlin K μ Kp Ts hL).1 ι A (key0 _)
  rw [key, inv_one, ENNReal.ofReal_one, one_smul] at h1
  exact h1

theorem norm_det_u {K : Type} [NormedField K] {n : ℕ} (y : GL (Fin n) K) (t : Fin n → Kˣ) (hy : Uni y)
    (ht : ∀ i, ‖(t i).val‖ = 1) : ‖(LinearMap.toMatrix' (trL (y * dg t).val)).det‖ = 1 := by
  rw [det_triangularRightMul _ (fun d c h => u_low y t hy h), norm_prod]
  exact Finset.prod_eq_one fun p _ => by rw [u_diag y t hy, ht]

theorem triangular_mulVecEquiv {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}
    (y : GL (Fin n) K) (t : Fin n → Kˣ) (hy : Uni y) (hdet : (LinearMap.toMatrix' (trL (y * dg t).val)).det ≠ 0)
    (b : Tri n → K) : tri (mvE _ hdet b) = tri b * (y * dg t).val := by
  rw [mulVecEquiv_apply₃]
  exact triangular_mulVec_triangularRightMul _ (fun d c h => u_low y t hy h) b

theorem part1 (hlin : St_lin) (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) Kp Ts (hL : Lc μ Kp Ts) (n : ℕ) (y : GL (Fin n) K) (t : Fin n → Kˣ) (hy : Uni y)
    (ht : ∀ i, ‖(t i).val‖ = 1) : ∃ e : (Tri n → K) ≃ᵐ (Tri n → K),
      MeasurePreserving e (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) ∧ ∀ b, tri (e b) = tri b * (y * dg t).val := by
  have hn := norm_det_u y t hy ht
  have hdet : (LinearMap.toMatrix' (trL (y * dg t).val)).det ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
  exact ⟨mvE _ hdet, mvE_pres hlin K μ Kp Ts hL _ hn hdet, triangular_mulVecEquiv y t hy hdet⟩

end GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
