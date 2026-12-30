import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliOperator.ComplexLieDerivatives

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ComplexCapelliOperatorSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

theorem exp_sq_zero (Y : Matrix (Fin n) (Fin n) ℂ) (hY : Y * Y = 0) : NormedSpace.exp Y = 1 + Y := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    rw [pow_eq_zero_of_le hm (by rw [sq]; exact hY), smul_zero]

theorem det_ex (a b : Fin n) (z : ℂ) (t : ℝ) :
    (ex (single a b z) t).val.det = if a = b then Complex.exp (t * z) else 1 := by
  rw [ex, IsUnit.unit_spec]
  have h1 : (t : ℂ) • (single a b z : Matrix (Fin n) (Fin n) ℂ) = single a b (t * z) := by
    rw [Matrix.smul_single, smul_eq_mul]
  rw [h1]
  split_ifs with hab
  · subst hab
    have h : (single a a (t * z) : Matrix (Fin n) (Fin n) ℂ) = diagonal (Pi.single a (t * z)) := by
      ext i j
      by_cases hi : i = a
      · subst hi
        by_cases hj : j = i
        · subst hj; simp
        · simp [Ne.symm hj]
      · simp [diagonal_apply, hi, Ne.symm hi]
    rw [h, Matrix.exp_diagonal, det_diagonal]
    simp only [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    rw [← Complex.exp_sum, Finset.sum_pi_single']
    simp
  · rw [exp_sq_zero _ (Matrix.single_mul_single_of_ne (h := Ne.symm hab) ..)]
    exact det_transvection_of_ne a b hab _

theorem contDiff_det_of₂ : ContDiff ℝ ∞ (fun x : V n => (Matrix.of x).det) := by
  simp only [Matrix.det_apply, Matrix.of_apply]
  refine ContDiff.sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact contDiff_const.mul (contDiff_prod fun i _ => contDiff_apply_apply ℝ ℂ (σ i) i)

end GeneralLinearForms.GodementJacquet.ComplexCapelliOperatorSum
