import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.SplittingComparison.ExponentialBasisMatrix

namespace AbsoluteGrothendieck.W72.SplittingComparison
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {n R : ℕ}
variable {y : Fin n → CC} {r : ℝ}

theorem constantCoeff_eq_sum_of_isMatrixInExpBasis {W : Matrix (Fin R) (Fin R) (PowerSeries CC)} {MW : Matrix (Fin n × Fin R) (Fin n × Fin R) (PowerSeries CC)}
    (hW : isMatrixInExpBasis y r W MW) (u i : Fin R) (b : Fin n) :
    PowerSeries.constantCoeff (W u i) = ∑ a, PowerSeries.constantCoeff (MW (a, u) (b, i)) := by
  have := congrArg PowerSeries.constantCoeff (hW.2 u i b)
  simpa [map_sum, constantCoeff_es₃] using this

theorem exists_isMatrixInExpBasis {P : PowerSeries CC → Prop}
    (hN : ∀ f, P f → ∃ g : Fin n → PowerSeries CC, (∀ i, Conv r (g i)) ∧ f = ∑ i, es (y i) * g i)
    {F : Matrix (Fin R) (Fin R) (PowerSeries CC)} (hP : ∀ u v b, P (F u v * es (y b))) :
    ∃ M, isMatrixInExpBasis y r F M := by
  choose g hg1 hg2 using fun q : Fin R × Fin R × Fin n => hN _ (hP q.1 q.2.1 q.2.2)
  exact ⟨fun k l => g (k.2, l.2, l.1) k.1, fun k l => hg1 _ _, fun u v b => hg2 (u, v, b)⟩

theorem conv_X_mul_derivative_combination (hr : 0 < r) {a b : PowerSeries CC} (ha : Conv r a) (hb : Conv r b) (c c' : CC) :
    Conv r (PowerSeries.X * PowerSeries.derivative (R := CC) a + PowerSeries.X * (PowerSeries.C c * a) + b -
      (a + PowerSeries.X * (a * PowerSeries.C c'))) := by
  refine conv_sub hr.le (conv_add hr.le (conv_add hr.le (conv_mul hr.le conv_X (conv_deriv hr ha))
    (conv_mul hr.le conv_X (conv_mul hr.le (conv_C c) ha))) hb)
    (conv_add hr.le ha (conv_mul hr.le conv_X (conv_mul hr.le ha (conv_C c'))))

theorem eigen_equation_in_expBasis (hI : cmInd y r) (hr : 0 < r) {W T : Matrix (Fin R) (Fin R) (PowerSeries CC)}
    {MW MT : Matrix (Fin n × Fin R) (Fin n × Fin R) (PowerSeries CC)} (x : Fin R → CC)
    (hW : isMatrixInExpBasis y r W MW) (hT : isMatrixInExpBasis y r T MT)
    (he : ∀ u i, PowerSeries.X * PowerSeries.derivative (R := CC) (W u i) + (T * W) u i =
      (1 + PowerSeries.C (x i) * PowerSeries.X) * W u i) :
    cmEig MW MT (fun k => y k.1) (fun l => x l.2 + y l.1) := by
  have hTW := isMatrixInExpBasis_mul hr.le hT hW
  unfold cmEig
  refine Matrix.ext fun k l => ?_
  obtain ⟨a0, u⟩ := k
  obtain ⟨b, i⟩ := l
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, entrywiseDerivative, constDiagonalMatrix, Matrix.map_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  have key := hI (fun a => PowerSeries.X * PowerSeries.derivative (R := CC) (MW (a, u) (b, i)) +
      PowerSeries.X * (PowerSeries.C (y a) * MW (a, u) (b, i)) + (MT * MW) (a, u) (b, i) -
      (MW (a, u) (b, i) + PowerSeries.X * (MW (a, u) (b, i) * PowerSeries.C (x i + y b))))
    (fun a => conv_X_mul_derivative_combination hr (hW.1 _ _) (hTW.1 _ _) _ _) ?_
  · exact sub_eq_zero.mp (congrFun key a0)
  have hA := hW.2 u i b
  have hB := hTW.2 u i b
  have hD := congrArg (PowerSeries.derivative (R := CC)) hA
  rw [map_sum] at hD
  simp only [Derivation.leibniz, exponentialBasis_derivative_es, smul_eq_mul] at hD
  have hsum : ∑ a, es (y a) * (PowerSeries.X * PowerSeries.derivative (R := CC) (MW (a, u) (b, i)) +
      PowerSeries.X * (PowerSeries.C (y a) * MW (a, u) (b, i)) + (MT * MW) (a, u) (b, i) -
      (MW (a, u) (b, i) + PowerSeries.X * (MW (a, u) (b, i) * PowerSeries.C (x i + y b)))) =
      PowerSeries.X * ∑ a, (es (y a) * PowerSeries.derivative (R := CC) (MW (a, u) (b, i)) +
        MW (a, u) (b, i) * (PowerSeries.C (y a) * es (y a))) + ∑ a, es (y a) * (MT * MW) (a, u) (b, i) -
      ∑ a, es (y a) * MW (a, u) (b, i) - PowerSeries.X * PowerSeries.C (x i + y b) * ∑ a, es (y a) * MW (a, u) (b, i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hsum, ← hD, ← hA, ← hB, map_add]
  linear_combination es (y b) * he u i

end
end
end AbsoluteGrothendieck.W72.SplittingComparison
