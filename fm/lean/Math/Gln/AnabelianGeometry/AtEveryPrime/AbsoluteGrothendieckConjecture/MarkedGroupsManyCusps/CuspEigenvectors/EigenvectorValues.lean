import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.CuspEigenvectors.EigenvectorValues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.CuspRelations


namespace AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Matrix AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem torsion_point_relations_of_eigenvector_atEveryPrime (hp2 : 2 ≤ p) {h R : ℕ} (k : ℕ)
    (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (hIsMat : isNullColMatrix Th)
    (P' : Matrix (Fin h) (Fin h) ℂ_[p]) (y : Fin h → ℂ_[p]) (hy : ∀ j, ∑ i, y i * P' i j = 0)
    (v : Fin R → MvPowerSeries (Fin h) ℂ_[p]) (hv : ∀ j, v j ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k))
    (hE : oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th *ᵥ v = fun i => logDerivation p P' (v i))
    (z : Fin h → ℂ_[p]) (hz : isLevelTorsionPoint p k z) :
    seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th) *ᵥ seriesVectorEval p z v = 0 ∧
      seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th) *ᵥ seriesVectorEval p z (directionalDerivationVector p y v) +
        seriesMatrixEval p z (directionalDerivationMatrix p y (oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th)) *ᵥ seriesVectorEval p z v = 0 := by
  set F := oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th with hFdef
  have hr0 := torsionRadius_pos (p := p) k
  have hFm : ∀ i j, F i j ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) := oneSubSenMatrix_mem_tateAlgebra_atEveryPrime p hp2 k Th hIsMat
  have hz' : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => torsion_norm_le_levelRadius_of_one_add_pow_eq_one p k (z m) (hz m)
  have hEi : ∀ i, ∑ j, F i j * v j = logDerivation p P' (v i) := fun i => congrFun hE i
  have hC := logDerivationVanishesAtTorsion_holds p
  constructor
  · funext i
    have h1 := (co_ev_sum p hz' Finset.univ (F i) v (hFm i) hv).2
    simp only [Matrix.mulVec, dotProduct, seriesMatrixEval, seriesVectorEval, Matrix.of_apply, Pi.zero_apply]
    rw [← h1, hEi i]
    exact (hC h k P' y (v i) (hv i) hy z hz).1
  · funext i
    have hDv : ∀ j, directionalDerivation p y (v j) ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) :=
      fun j => directionalDerivation_mem_tateAlgebra p hr0 y (hv j)
    have hDF : ∀ j, directionalDerivation p y (F i j) ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) :=
      fun j => directionalDerivation_mem_tateAlgebra p hr0 y (hFm i j)
    have h1 := co_ev_sum p hz' Finset.univ (F i) (fun j => directionalDerivation p y (v j)) (hFm i) hDv
    have h2 := co_ev_sum p hz' Finset.univ (fun j => directionalDerivation p y (F i j)) v hDF hv
    simp only [Matrix.mulVec, dotProduct, seriesMatrixEval, seriesVectorEval, directionalDerivationVector, directionalDerivationMatrix, Matrix.of_apply,
      Pi.add_apply, Pi.zero_apply]
    rw [← h1.2, ← h2.2, ← evalCpPowerSeries_add p hz' h1.1 h2.1, ← Finset.sum_add_distrib]
    have h3 : ∑ j, (F i j * directionalDerivation p y (v j) + directionalDerivation p y (F i j) * v j) =
        directionalDerivation p y (∑ j, F i j * v j) := by
      rw [directionalDerivation_sum]
      exact Finset.sum_congr rfl fun j _ => (directionalDerivation_mul p y _ _).symm
    rw [h3, hEi i]
    exact (hC h k P' y (v i) (hv i) hy z hz).2

end

end AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations
