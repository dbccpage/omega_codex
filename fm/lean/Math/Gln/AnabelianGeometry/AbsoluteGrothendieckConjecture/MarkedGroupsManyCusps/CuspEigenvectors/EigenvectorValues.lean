import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.CuspEigenvectors.LinearCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.CuspRelations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.TorsionPointVanishing
namespace AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Matrix AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem torsion_point_relations_of_eigenvector (hp2 : p ≠ 2) {h R : ℕ} (k : ℕ)
    (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (hIsMat : isNullColMatrix Th)
    (P' : Matrix (Fin h) (Fin h) ℂ_[p]) (y : Fin h → ℂ_[p]) (hy : ∀ j, ∑ i, y i * P' i j = 0)
    (v : Fin R → MvPowerSeries (Fin h) ℂ_[p]) (hv : ∀ j, v j ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k))
    (hE : oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th *ᵥ v = fun i => logDerivation p P' (v i))
    (z : Fin h → ℂ_[p]) (hz : isLevelTorsionPoint p k z) :
    seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) *ᵥ seriesVectorEval p z v = 0 ∧
      seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) *ᵥ seriesVectorEval p z (directionalDerivationVector p y v) +
        seriesMatrixEval p z (directionalDerivationMatrix p y (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th)) *ᵥ seriesVectorEval p z v = 0 := by
  set F := oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th with hFdef
  have hr0 := torsionRadius_pos (p := p) k
  have hFm : ∀ i j, F i j ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) := co_A_mem p hp2 k Th hIsMat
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

theorem evalCpPowerSeries_X₂ {h : ℕ} (z : Fin h → ℂ_[p]) (l : Fin h) : evalCpPowerSeries p z (X l) = z l := by
  unfold evalCpPowerSeries
  rw [tsum_eq_single (Finsupp.single l 1)]
  · rw [coeff_X, if_pos rfl, one_mul, Finset.prod_eq_single l]
    · simp
    · intro b _ hb
      simp [Finsupp.single_apply, Ne.symm hb]
    · simp
  · intro M hM
    rw [coeff_X, if_neg hM, zero_mul]

theorem ev_1X {h : ℕ} (z : Fin h → ℂ_[p]) (l : Fin h) :
    evalCpPowerSeries p z (1 + X l) = 1 + z l := by
  have hz : ∀ k, ‖z k‖ ≤ ∑ j, ‖z j‖ := fun k =>
    Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ k)
  rw [evalCpPowerSeries_add p hz (tateAlgebraEqualRadius ℂ_[p] h _).one_mem (co_X_mem p _ l), evalCpPowerSeries_one,
    evalCpPowerSeries_X₂]

theorem toC_vc {g m : ℕ} (c : Fin m) (i : Fin (g * 2 + m)) :
    seriesToPadicComplex p (cuspEigenvector p g m c i) = if i = cu g c then 1 + X (cu g c) else 0 := by
  ext M
  rw [coeff_seriesToPadicComplex]
  by_cases hi : i = cu g c
  · subst hi
    simp [cuspEigenvector, coeff_one, coeff_X]
  · simp [cuspEigenvector, hi, Pi.single_apply]

theorem directionalDerivation_one_add_X {h : ℕ} (y : Fin h → ℂ_[p]) (l : Fin h) (hy : y l = 0) :
    directionalDerivation p y (1 + X l) = 0 := by
  unfold directionalDerivation invariantDerivationPadicComplex powerSeriesPartialDeriv
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = l
  · subst hj
    rw [hy, zero_smul]
  · rw [map_add, pderiv_one, pderiv_X_of_ne (Ne.symm hj)]
    simp

theorem ev_vc {g m : ℕ} (c : Fin m) (z : Fin (g * 2 + m) → ℂ_[p]) (hz : z (cu g c) = 0)
    (y : Fin (g * 2 + m) → ℂ_[p]) (hy : y (cu g c) = 0) :
    seriesVectorEval p z (fun i => seriesToPadicComplex p (cuspEigenvector p g m c i)) = Pi.single (cu g c) 1 ∧
      seriesVectorEval p z (directionalDerivationVector p y (fun i => seriesToPadicComplex p (cuspEigenvector p g m c i))) = 0 := by
  constructor
  · funext i
    simp only [seriesVectorEval, toC_vc]
    by_cases hi : i = cu g c
    · subst hi
      rw [if_pos rfl, ev_1X, hz, add_zero, Pi.single_eq_same]
    · rw [if_neg hi, evalCpPowerSeries_zero, Pi.single_eq_of_ne hi]
  · funext i
    simp only [seriesVectorEval, directionalDerivationVector, toC_vc, Pi.zero_apply]
    by_cases hi : i = cu g c
    · rw [if_pos hi, directionalDerivation_one_add_X p y _ hy, evalCpPowerSeries_zero]
    · rw [if_neg hi, directionalDerivation_zero, evalCpPowerSeries_zero]

end
end AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations
