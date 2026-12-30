import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.RealDerivatives.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealDeterminantSmooth
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (V U vl uv ex ex_zero ex_deriv rep_of elemDeriv_eq_deriv Rep Rep.chain smooth_smul_add smooth_elemDeriv)

variable {n : ℕ}

theorem det_ne (h : GL (Fin n) ℝ) : h.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det h.val).1 h.isUnit).ne_zero

theorem contDiff_det_of₃ : ContDiff ℝ ∞ (fun x : V n => (Matrix.of x).det) := by
  simp only [Matrix.det_apply, Matrix.of_apply]
  refine ContDiff.sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact contDiff_const.mul (contDiff_prod fun i _ => contDiff_apply_apply ℝ ℝ (σ i) i)

theorem exp_sq_zero (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y * Y = 0) : NormedSpace.exp Y = 1 + Y := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    rw [pow_eq_zero_of_le hm (by rw [sq]; exact hY), smul_zero]

theorem det_ex (a b : Fin n) (t : ℝ) :
    (ex (single a b 1) t).val.det = if a = b then Real.exp t else 1 := by
  rw [ex, IsUnit.unit_spec]
  split_ifs with hab
  · subst hab
    have h : t • (single a a 1 : Matrix (Fin n) (Fin n) ℝ) = diagonal (Pi.single a t) := by
      ext i j
      by_cases hi : i = a
      · subst hi
        by_cases hj : j = i
        · subst hj; simp
        · simp [Ne.symm hj]
      · simp [diagonal_apply, hi, Ne.symm hi]
    rw [h, Matrix.exp_diagonal, det_diagonal]
    simp only [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
    rw [← Real.exp_sum, Finset.sum_pi_single']
    simp
  · have h1 : t • (single a b 1 : Matrix (Fin n) (Fin n) ℝ) = single a b t := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h1, exp_sq_zero _ (Matrix.single_mul_single_of_ne (h := Ne.symm hab) ..)]
    exact det_transvection_of_ne a b hab t

end GeneralLinearForms.GodementJacquet.RealDeterminantSmooth
