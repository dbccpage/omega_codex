import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.GeometricMean
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section scale
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}

def dg (t : K) : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun i => t ^ (i : ℕ)
def dg' (t : K) : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun i => (t ^ (i : ℕ))⁻¹

theorem dg_mul_inv {t : K} (ht : t ≠ 0) : dg' t * dg t = (1 : Matrix (Fin n) (Fin n) K) ∧
    dg t * dg' t = (1 : Matrix (Fin n) (Fin n) K) := by
  constructor <;>
  · rw [dg, dg', Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i
    first | exact inv_mul_cancel₀ (pow_ne_zero _ ht) | exact mul_inv_cancel₀ (pow_ne_zero _ ht)

theorem dg_conj_apply₃ (t : K) (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (dg' t * M * dg t : Matrix (Fin n) (Fin n) K) i j = (t ^ (i : ℕ))⁻¹ * M i j * t ^ (j : ℕ) := by
  simp [dg, dg', Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem scale_off {t : K} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {M : Matrix (Fin n) (Fin n) K} (hI : Int M)
    (hlow : ∀ i j, j < i → ‖M i j‖ ≤ ‖t‖ ^ n) {i j : Fin n} (hij : i ≠ j) :
    ‖(dg' t * M * dg t : Matrix (Fin n) (Fin n) K) i j‖ < 1 := by
  rw [dg_conj_apply₃, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow]
  have htp : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hpi : 0 < ‖t‖ ^ (i : ℕ) := pow_pos htp _
  rw [inv_mul_eq_div, div_mul_eq_mul_div, div_lt_one hpi]
  rcases lt_or_gt_of_ne hij with h | h
  ·
    calc ‖M i j‖ * ‖t‖ ^ (j : ℕ) ≤ 1 * ‖t‖ ^ (j : ℕ) := mul_le_mul_of_nonneg_right (hI i j) (pow_nonneg htp.le _)
      _ = ‖t‖ ^ (j : ℕ) := one_mul _
      _ < ‖t‖ ^ (i : ℕ) := pow_lt_pow_right_of_lt_one₀ htp ht h
  ·
    calc ‖M i j‖ * ‖t‖ ^ (j : ℕ) ≤ ‖t‖ ^ n * ‖t‖ ^ (j : ℕ) :=
          mul_le_mul_of_nonneg_right (hlow i j h) (pow_nonneg htp.le _)
      _ = ‖t‖ ^ (n + (j : ℕ)) := (pow_add _ _ _).symm
      _ < ‖t‖ ^ (i : ℕ) := pow_lt_pow_right_of_lt_one₀ htp ht (by omega)

theorem scale_diag (t : K) (ht0 : t ≠ 0) (M : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    (dg' t * M * dg t : Matrix (Fin n) (Fin n) K) i i = M i i := by
  rw [dg_conj_apply₃, mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht0), one_mul]
end scale
end ArtinGaloisProofs.SchurConjugationElimination
