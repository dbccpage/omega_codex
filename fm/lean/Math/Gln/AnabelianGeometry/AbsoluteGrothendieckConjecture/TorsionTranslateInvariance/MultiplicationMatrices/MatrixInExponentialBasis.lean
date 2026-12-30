import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.MatrixGaussNorm

namespace AbsoluteGrothendieck.W72.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {n : ℕ} {y : Fin n → CC}
  {F G : PowerSeries CC} {m m' : Matrix (Fin n) (Fin n) (PowerSeries CC)}

def IsMultiplicationMatrix (y : Fin n → CC) (F : PowerSeries CC) (m : Matrix (Fin n) (Fin n) (PowerSeries CC)) : Prop :=
  ∀ b, F * es (y b) = ∑ a, es (y a) * m a b

theorem isMultiplicationMatrix_one : IsMultiplicationMatrix y 1 (1 : Matrix (Fin n) (Fin n) (PowerSeries CC)) := fun b => by
  simp [Matrix.one_apply]

theorem isMultiplicationMatrix_add (h : IsMultiplicationMatrix y F m) (h' : IsMultiplicationMatrix y G m') : IsMultiplicationMatrix y (F + G) (m + m') := fun b => by
  rw [add_mul, h b, h' b, ← Finset.sum_add_distrib]
  simp [mul_add]

theorem isMultiplicationMatrix_sub (h : IsMultiplicationMatrix y F m) (h' : IsMultiplicationMatrix y G m') : IsMultiplicationMatrix y (F - G) (m - m') := fun b => by
  rw [sub_mul, h b, h' b, ← Finset.sum_sub_distrib]
  simp [mul_sub]

theorem isMultiplicationMatrix_mul (h : IsMultiplicationMatrix y F m) (h' : IsMultiplicationMatrix y G m') : IsMultiplicationMatrix y (F * G) (m * m') := fun c => by
  calc F * G * es (y c) = F * (G * es (y c)) := mul_assoc _ _ _
    _ = ∑ b, (F * es (y b)) * m' b c := by
      rw [h' c, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm
    _ = ∑ b, ∑ a, es (y a) * m a b * m' b c := Finset.sum_congr rfl fun b _ => by rw [h b, Finset.sum_mul]
    _ = ∑ a, es (y a) * (m * m') a c := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      simp_rw [mul_assoc]

theorem isMultiplicationMatrix_pow (h : IsMultiplicationMatrix y F m) (k : ℕ) : IsMultiplicationMatrix y (F ^ k) (m ^ k) := by
  induction k with
  | zero => simpa using (isMultiplicationMatrix_one : IsMultiplicationMatrix y 1 (1 : Matrix (Fin n) (Fin n) (PowerSeries CC)))
  | succ k ih => rw [pow_succ, pow_succ]; exact isMultiplicationMatrix_mul ih h

theorem isMultiplicationMatrix_prod {h : ℕ} (F : Fin h → PowerSeries CC) (A : Fin h → Matrix (Fin n) (Fin n) (PowerSeries CC))
    (hA : ∀ i, IsMultiplicationMatrix y (F i) (A i)) : IsMultiplicationMatrix y (∏ i, F i) (List.ofFn A).prod := by
  induction h with
  | zero => simpa using (isMultiplicationMatrix_one : IsMultiplicationMatrix y 1 (1 : Matrix (Fin n) (Fin n) (PowerSeries CC)))
  | succ h ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    exact isMultiplicationMatrix_mul (hA 0) (ih (fun i => F i.succ) (fun i => A i.succ) (fun i => hA i.succ))

theorem isMultiplicationMatrix_diagonal_exp (z : CC) : IsMultiplicationMatrix y (es z) (Matrix.diagonal fun _ => es z) := fun b => by
  simp [Matrix.diagonal_apply, mul_comm]

theorem isMultiplicationMatrix_unique [IsUltrametricDist CC] {r : ℝ} (hr : 0 ≤ r)
    (hind : ∀ g : Fin n → PowerSeries CC, (∀ i, Conv r (g i)) → ∑ i, es (y i) * g i = 0 → g = 0)
    (h : IsMultiplicationMatrix y F m) (h' : IsMultiplicationMatrix y F m') (hc : MatrixConvergesOn r m) (hc' : MatrixConvergesOn r m') : m = m' := by
  refine Matrix.ext fun a b => ?_
  have := hind (fun a => m a b - m' a b) (fun a => conv_sub hr (hc a b) (hc' a b)) (by
    simp only [mul_sub, Finset.sum_sub_distrib, ← h b, ← h' b, sub_self])
  exact sub_eq_zero.1 (congrFun this a)
end

end
end AbsoluteGrothendieck.W72.Mult
