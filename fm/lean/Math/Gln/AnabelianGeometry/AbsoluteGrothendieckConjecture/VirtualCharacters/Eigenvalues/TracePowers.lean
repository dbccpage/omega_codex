import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Eigenvalues.Diagonalisable

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.FiniteOrderEigenvalues
open ComplexConjugate

set_option autoImplicit false

theorem pow_conj_diag {d : ℕ} (M S S' : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ)
    (h1 : S * S' = 1) (h2 : S' * S = 1) (hM : M = S * Matrix.diagonal w * S') (k : ℕ) :
    M ^ k = S * Matrix.diagonal (w ^ k) * S' := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Pi.one_def, Matrix.diagonal_one, Matrix.mul_one, h1]
  | succ k ih =>
    rw [pow_succ, ih, hM]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S' S, h2, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _)
      (Matrix.diagonal _), Matrix.diagonal_mul_diagonal, pow_succ]
    rfl

theorem trace_conj_diag {d : ℕ} (S S' : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ)
    (h2 : S' * S = 1) : (S * Matrix.diagonal w * S').trace = ∑ i, w i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.trace_diagonal]

theorem norm_root {e : ℕ} (he : 0 < e) {w : ℂ} (hw : w ^ e = 1) : ‖w‖ = 1 := by
  have : ‖w‖ ^ e = 1 := by rw [← norm_pow, hw, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) he.ne').mp this

theorem conj_root {e : ℕ} (he : 0 < e) {w : ℂ} (hw : w ^ e = 1) : conj w = w ^ (e - 1) := by
  have hn := norm_root he hw
  have hw0 : w ≠ 0 := by rintro rfl; simp at hn
  have h1 : conj w * w = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  have h2 : w ^ (e - 1) * w = 1 := by rw [← pow_succ, Nat.sub_add_cancel he, hw]
  exact mul_right_cancel₀ hw0 (h1.trans h2.symm)

end AbsoluteGrothendieck.VirtualCharacterLemmas.FiniteOrderEigenvalues
