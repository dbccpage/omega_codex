import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.BoundedSeries

namespace AbsoluteGrothendieck.W72.SplittingComparison
noncomputable section

section
variable {CC : Type} [Field CC] {ι : Type} [Fintype ι] [DecidableEq ι]

def entrywiseDerivative (M : Matrix ι ι (PowerSeries CC)) : Matrix ι ι (PowerSeries CC) := M.map (PowerSeries.derivative (R := CC))
def constDiagonalMatrix (l : ι → CC) : Matrix ι ι (PowerSeries CC) := Matrix.diagonal fun k => PowerSeries.C (l k)

theorem entrywiseDerivative_mul (A B : Matrix ι ι (PowerSeries CC)) : entrywiseDerivative (A * B) = entrywiseDerivative A * B + A * entrywiseDerivative B := by
  ext i j
  simp only [entrywiseDerivative, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem cm_cancel {W A M : Matrix ι ι (PowerSeries CC)}
    (hW : W * A = (PowerSeries.X : PowerSeries CC) • (1 : Matrix ι ι (PowerSeries CC))) (h : W * M = 0) :
    M = 0 := by
  have hd : W.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hW
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ PowerSeries.X_ne_zero this.symm
  have h2 : W.adjugate * (W * M) = W.det • M := by
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [h, Matrix.mul_zero] at h2
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h2 i) j
  simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at this
  simpa using (mul_eq_zero.mp this.symm).resolve_left hd

theorem matrix_eq_zero_of_X_smul_eq_zero {M : Matrix ι ι (PowerSeries CC)} (h : (PowerSeries.X : PowerSeries CC) • M = 0) : M = 0 := by
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h i) j
  simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at this
  simpa using (mul_eq_zero.mp this).resolve_left PowerSeries.X_ne_zero

theorem cm_comm {W A : Matrix ι ι (PowerSeries CC)}
    (hW : W * A = (PowerSeries.X : PowerSeries CC) • (1 : Matrix ι ι (PowerSeries CC))) :
    A * W = (PowerSeries.X : PowerSeries CC) • (1 : Matrix ι ι (PowerSeries CC)) := by
  have : W * (A * W - (PowerSeries.X : PowerSeries CC) • 1) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hW, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_one, sub_self]
  exact sub_eq_zero.mp (cm_cancel hW this)

def cmEig (W T : Matrix ι ι (PowerSeries CC)) (La l : ι → CC) : Prop :=
  (PowerSeries.X : PowerSeries CC) • entrywiseDerivative W + (PowerSeries.X : PowerSeries CC) • (constDiagonalMatrix La * W) + T * W =
    W + (PowerSeries.X : PowerSeries CC) • (W * constDiagonalMatrix l)

end
end
end AbsoluteGrothendieck.W72.SplittingComparison
