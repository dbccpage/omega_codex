import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.BigBruhatCell

open Matrix

namespace GeneralLinearForms.GodementJacquet.BigCellBumpFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {n : ℕ}

theorem real_diagonalUnit_mul (t t' : Fin n → ℝˣ) : dg t * dg t' = dg (t * t') := by
  apply Units.ext
  simp [dg, diagonal_mul_diagonal]

theorem real_diagonalUnit_one : dg (1 : Fin n → ℝˣ) = 1 := by
  apply Units.ext
  simp [dg]

theorem real_diagonalUnit_inv_val (t : Fin n → ℝˣ) : ((dg t)⁻¹ : GL (Fin n) ℝ).val = diagonal fun i => ((t i)⁻¹ : ℝˣ).val := rfl

theorem uni_conj (t : Fin n → ℝˣ) {y : GL (Fin n) ℝ} (hy : Uni y) : Uni (dg t * y * (dg t)⁻¹) := by
  intro a b hba
  rw [Units.val_mul, Units.val_mul, real_diagonalUnit_inv_val, mul_diagonal]
  change (diagonal (fun i => (t i : ℝ)) * y.val) a b * _ = _
  rw [diagonal_mul, hy a b hba]
  split_ifs with h
  · subst h; simp
  · simp

theorem upper_det {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ a b : Fin n, b < a → M a b = 0) :
    M.det = ∏ i, M i i :=
  Matrix.det_of_upperTriangular (fun i j h => hM i j h)

theorem uni_det {z : GL (Fin n) ℝ} (hz : Uni z) : z.val.det = 1 := by
  rw [upper_det (fun a b h => by rw [hz a b h.le, if_neg (ne_of_gt h)])]
  apply Finset.prod_eq_one
  intro i _
  rw [hz i i le_rfl, if_pos rfl]

theorem uni_inv {z : GL (Fin n) ℝ} (hz : Uni z) : z.inv = z.val.adjugate := by
  have : z.inv = (z.val)⁻¹ := coe_units_inv z
  rw [this, inv_def, uni_det hz, Ring.inverse_one, one_smul]

theorem tri_dec {g : GL (Fin n) ℝ} (hg : ∀ a b : Fin n, b < a → g.val a b = 0) :
    ∃ (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ), Uni y ∧ g = y * dg t := by
  have hdet : g.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  rw [upper_det hg, Finset.prod_ne_zero_iff] at hdet
  let t : Fin n → ℝˣ := fun i => Units.mk0 (g.val i i) (hdet i (Finset.mem_univ i))
  refine ⟨g * (dg t)⁻¹, t, ?_, by group⟩
  intro a b hba
  rw [Units.val_mul, real_diagonalUnit_inv_val, mul_diagonal]
  rcases hba.lt_or_eq with h | h
  · rw [hg a b h, zero_mul, if_neg (ne_of_gt h)]
  · subst h
    simp only [t, Units.val_inv_eq_inv_val, Units.val_mk0, if_pos rfl]
    exact mul_inv_cancel₀ (hdet b (Finset.mem_univ b))

end

end GeneralLinearForms.GodementJacquet.BigCellBumpFunction
