import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.CoefficientwiseSum

namespace AbsoluteGrothendieck.W72.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] {n : ℕ}
  {ι : Type*} {r : ℝ}

theorem Rp_matrixOfSum (hr : 0 < r) (c : ι → CC) (X : ι → Matrix (Fin n) (Fin n) (PowerSeries CC)) (B : ι → ℝ)
    (hX : ∀ I, MatrixGaussNormLe r (B I) (X I)) (hT : Tendsto (fun I => ‖c I‖ * B I) cofinite (𝓝 0)) {y : Fin n → CC}
    (FI : ι → PowerSeries CC) (hR : ∀ I, IsMultiplicationMatrix y (FI I) (X I)) (F : PowerSeries CC)
    (hFs : ∀ k, Summable fun I => c I * PowerSeries.coeff k (FI I))
    (hF : ∀ k, PowerSeries.coeff k F = ∑' I, c I * PowerSeries.coeff k (FI I)) :
    IsMultiplicationMatrix y F (coeffwiseMatrixSum c X) := fun b => by
  ext k
  have hS := summable_mul_coeff_of_matrixBound c X B hr hX hT
  calc PowerSeries.coeff k (F * es (y b))
      = ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal k : Finset (ℕ × ℕ)), ∑' I, c I * PowerSeries.coeff q.1 (FI I) * PowerSeries.coeff q.2 (es (y b)) := by
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hF, tsum_mul_right]
    _ = ∑' I, ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal k : Finset (ℕ × ℕ)), c I * PowerSeries.coeff q.1 (FI I) * PowerSeries.coeff q.2 (es (y b)) := by
        exact (Summable.tsum_finsetSum
          (f := fun (q : ℕ × ℕ) I => c I * PowerSeries.coeff q.1 (FI I) * PowerSeries.coeff q.2 (es (y b)))
          fun q _ => (hFs q.1).mul_right (PowerSeries.coeff q.2 (es (y b)))).symm
    _ = ∑' I, c I * PowerSeries.coeff k (∑ a, es (y a) * X I a b) := by
        refine tsum_congr fun I => ?_
        rw [← hR I b, PowerSeries.coeff_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ = ∑' I, ∑ a, ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal k : Finset (ℕ × ℕ)),
          PowerSeries.coeff q.1 (es (y a)) * (c I * PowerSeries.coeff q.2 (X I a b)) := by
        refine tsum_congr fun I => ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [PowerSeries.coeff_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ = ∑ a, ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal k : Finset (ℕ × ℕ)),
          ∑' I, PowerSeries.coeff q.1 (es (y a)) * (c I * PowerSeries.coeff q.2 (X I a b)) := by
        rw [Summable.tsum_finsetSum (f := fun (a : Fin n) I => ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal k : Finset (ℕ × ℕ)),
            PowerSeries.coeff q.1 (es (y a)) * (c I * PowerSeries.coeff q.2 (X I a b)))
          fun a _ => summable_sum fun q _ => (hS a b q.2).mul_left (PowerSeries.coeff q.1 (es (y a)))]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Summable.tsum_finsetSum
          (f := fun (q : ℕ × ℕ) I => PowerSeries.coeff q.1 (es (y a)) * (c I * PowerSeries.coeff q.2 (X I a b)))
          fun q _ => (hS a b q.2).mul_left (PowerSeries.coeff q.1 (es (y a)))
    _ = PowerSeries.coeff k (∑ a, es (y a) * coeffwiseMatrixSum c X a b) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [tsum_mul_left, coeff_coeffwiseMatrixSum]
end

end
end AbsoluteGrothendieck.W72.Mult
