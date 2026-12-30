import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.SplittingComparison.MatrixDerivative

namespace AbsoluteGrothendieck.W72.SplittingComparison
noncomputable section

section
variable {CC : Type} [Field CC] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem constDiagonalMatrix_sub (a b : ι → CC) : constDiagonalMatrix (a - b) = constDiagonalMatrix a - constDiagonalMatrix b := by
  unfold constDiagonalMatrix; rw [Matrix.diagonal_sub]; congr 1; ext k; simp

theorem cm_mat (W0 W1 A10 A20 A11 A21 T0 T1 F G H E : Matrix ι ι (PowerSeries CC)) (La0 La1 l0 l1 : ι → CC)
    (hT0 : T0 = W0 * A10) (hS0 : (PowerSeries.X : PowerSeries CC) • (1 : Matrix ι ι (PowerSeries CC)) = W0 * A20)
    (hT1 : T1 = W1 * A11) (hS1 : (PowerSeries.X : PowerSeries CC) • (1 : Matrix ι ι (PowerSeries CC)) = W1 * A21)
    (hF : T1 = T0 + (PowerSeries.X : PowerSeries CC) • F)
    (he0 : cmEig W0 T0 La0 l0) (he1 : cmEig W1 T1 La1 l1)
    (hG : G = A10 * W1 + A20 * (F * W1 + entrywiseDerivative W1 + constDiagonalMatrix La1 * W1 - W1 * constDiagonalMatrix l1))
    (hH : H = A11 * W0 + A21 * (-(F * W0) + entrywiseDerivative W0 + constDiagonalMatrix La0 * W0 - W0 * constDiagonalMatrix l0))
    (hE : E = (G * constDiagonalMatrix l1 - constDiagonalMatrix l0 * G - entrywiseDerivative G) * H) :
    W1 = W0 * G ∧ W0 = W1 * H ∧ G * H = 1 ∧ E * G = G * constDiagonalMatrix l1 - constDiagonalMatrix l0 * G - entrywiseDerivative G ∧
      (PowerSeries.X : PowerSeries CC) • E = A20 * (F + constDiagonalMatrix (La1 - La0)) * W0 := by
  unfold cmEig at he0 he1
  have h1 : W1 = W0 * G := by
    rw [hG, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hT0, ← hS0, Matrix.smul_mul,
      Matrix.one_mul]
    have : T0 = T1 - (PowerSeries.X : PowerSeries CC) • F := by rw [hF]; abel
    rw [this, Matrix.sub_mul, Matrix.smul_mul]
    rw [← sub_eq_zero, ← neg_eq_zero]
    convert sub_eq_zero.mpr he1 using 1
    simp only [smul_sub, smul_add]
    abel
  have h2 : W0 = W1 * H := by
    rw [hH, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hT1, ← hS1, Matrix.smul_mul,
      Matrix.one_mul, hF, Matrix.add_mul, Matrix.smul_mul]
    rw [← sub_eq_zero, ← neg_eq_zero]
    convert sub_eq_zero.mpr he0 using 1
    simp only [smul_sub, smul_add, smul_neg]
    abel
  have hS0' := hS0.symm
  have h3 : G * H = 1 := by
    have : W0 * (G * H - 1) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← h1, ← h2, Matrix.mul_one, sub_self]
    exact sub_eq_zero.mp (cm_cancel hS0' this)
  have h3' : H * G = 1 := mul_eq_one_comm.mp h3
  have h4 : E * G = G * constDiagonalMatrix l1 - constDiagonalMatrix l0 * G - entrywiseDerivative G := by
    rw [hE, Matrix.mul_assoc, h3', Matrix.mul_one]
  refine ⟨h1, h2, h3, h4, ?_⟩
  have h5 : W0 * (G * constDiagonalMatrix l1 - constDiagonalMatrix l0 * G - entrywiseDerivative G) = (F + constDiagonalMatrix (La1 - La0)) * W0 * G := by
    apply matrix_eq_zero_of_X_smul_eq_zero (M := W0 * (G * constDiagonalMatrix l1 - constDiagonalMatrix l0 * G - entrywiseDerivative G) - (F + constDiagonalMatrix (La1 - La0)) * W0 * G) ?_ |> sub_eq_zero.mp
    have e1 := he1
    rw [h1, entrywiseDerivative_mul, hF] at e1
    have e0 := congrArg (· * G) he0
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc] at e0
    have z := congrArg₂ (fun a b => a - b) (sub_eq_zero.mpr e1) (sub_eq_zero.mpr e0)
    simp only [sub_zero] at z
    refine neg_eq_zero.mp (Eq.trans ?_ z)
    rw [constDiagonalMatrix_sub]
    simp only [smul_sub, smul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have h6 : W0 * E = (F + constDiagonalMatrix (La1 - La0)) * W0 := by
    rw [hE, ← Matrix.mul_assoc, h5, Matrix.mul_assoc, h3, Matrix.mul_one]
  have h7 := congrArg (A20 * ·) h6
  rw [← Matrix.mul_assoc, cm_comm hS0', Matrix.smul_mul, Matrix.one_mul] at h7
  rw [h7, Matrix.mul_assoc]

end
end
end AbsoluteGrothendieck.W72.SplittingComparison
