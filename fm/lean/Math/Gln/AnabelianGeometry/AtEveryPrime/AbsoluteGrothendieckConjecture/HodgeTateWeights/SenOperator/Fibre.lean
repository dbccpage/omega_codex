import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.Fibre
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement


namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenOperatorDepthTwo.Top
  MvPowerSeries Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem sen_operator_fibre_atEveryPrime : SenMatrixIsDerivativeOnFibreAtOneAtEveryPrime p := by
  intro hp3 d e R act c up U T hB
  obtain ⟨hHT, hU, H1, n1, c1, hS⟩ := hB
  obtain ⟨hH1, hH1G, -, -, ⟨t, u, hL⟩, hSen⟩ := hS
  have hp2 : 2 ≤ p := by omega
  obtain ⟨hv0, hv1, hcn, -, -, -, -⟩ :=
    AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tiltRadiiCofinal_holds_atEveryPrime p hp3 (AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p) (AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltDataAtEveryPrime p hp2)
  have hc01 := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.sharpRadiusElement_norm_pos_and_lt_one (AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltDataAtEveryPrime p hp2)
    ((AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltDataAtEveryPrime p hp2).eps 0 - 1) 0 hv0 hv1
  set c0 := AbsoluteGrothendieck.SenDataFromTilt.Arch.sharpRadiusElement p (AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltDataAtEveryPrime p hp2) ((AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltDataAtEveryPrime p hp2).eps 0 - 1) 0
  have hRep := isContinuousPadicRep_constantCoeff act U hU H1 hH1G
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative_atEveryPrime p (Fin R) H1 _ hp2 hH1 hRep
  obtain ⟨hd, hdense⟩ := (hSen t u hL).2 0
  rw [← hcn 0] at hd hdense
  have hkey : ∀ v w, hasSenDerivativeAtRadius p act ‖c0‖ H1 U v w → ∀ i,
      ∑ j, Θ i j * constantCoeff (v j) = ∑ j, constantCoeff (T i j) * constantCoeff (v j) := by
    intro v w hD i
    have h1 := hΘ.1 _ _ (tendsto_cofinite_zero_of_finite p _) (hasSenDerivAt_constantCoeff act U c0 hc01.1 hc01.2 H1 v w hD)
    rw [← infiniteMatrixMulVec_fin_apply, ← congrFun h1 i, hd v w hD]
    simp only [map_add, constantCoeff_operator_eq_zero_of_logIdentity hHT hL, zero_add, Matrix.mulVec, dotProduct, map_sum, map_mul]
  let M : Matrix (Fin R) (Fin R) ℂ_[p] := Matrix.of Θ - Matrix.of fun i j => constantCoeff (T i j)
  let L : (Fin R → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → ℂ_[p]) := M.mulVecLin
  have hcl : IsClosed {y : Fin R → ℂ_[p] | L y = 0} :=
    isClosed_eq (LinearMap.continuous_of_finiteDimensional L) continuous_const
  have hker : ∀ v w, hasSenDerivativeAtRadius p act ‖c0‖ H1 U v w → L (fun j => constantCoeff (v j)) = 0 := by
    intro v w hD
    funext i
    simp only [L, M, Matrix.mulVecLin_apply, Pi.zero_apply, Matrix.mulVec, dotProduct]
    simp only [Matrix.sub_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hkey v w hD i, sub_self]
  have hmem : ∀ j, L (Pi.single j 1) = 0 := by
    intro j
    let ej : Fin R → ℂ_[p] := Pi.single j 1
    show L ej = 0
    refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    have hone : ∀ i, (C (ej i) : padicComplexPowerSeries p (d + 1 + e)) ∈
        tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) ‖c0‖ := fun i =>
      AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.mem_tateAlgebraEqualRadius_of_norm_coeff_le_one hc01.1.le hc01.2 fun I => by
        rw [coeff_C]
        split_ifs
        · simp only [ej, Pi.single_apply]
          split_ifs <;> simp
        · simp
    obtain ⟨k, a, u', hu', hlt⟩ := hdense (fun i => C (ej i)) hone ε hε
    refine ⟨∑ l, a l • fun i => constantCoeff (u' l i), ?_, ?_⟩
    · show L _ = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      obtain ⟨w, hw⟩ := hu' l
      rw [map_smul, hker _ w hw, smul_zero]
    · have hm : ∀ i, C (ej i) - ∑ l, C (a l) * u' l i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) ‖c0‖ :=
        fun i => (tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) ‖c0‖).sub_mem (hone i)
          ((tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) ‖c0‖).sum_mem fun l _ => by
            obtain ⟨w, hw⟩ := hu' l
            rw [← smul_eq_C_mul]
            exact (AbsoluteGrothendieck.PadicPeriodAnalysis.Split.tateSubmodule (C' := ℂ_[p]) (g := d + 1 + e) ‖c0‖).smul_mem _ (hw.1 i))
      rw [dist_eq_norm]
      refine (pi_norm_lt_iff hε).2 fun i => lt_of_le_of_lt ?_ hlt
      have h2 := AbsoluteGrothendieck.PadicPeriodAnalysis.Split.norm_coeff_mul_weight_le_vectorGaussNorm hm i 0
      simp only [Finsupp.prod_zero_index, mul_one, coeff_zero_eq_constantCoeff_apply] at h2
      refine le_of_eq_of_le ?_ h2
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul,
        constantCoeff_C]
  have hEq : (Θ : Fin R → Fin R → ℂ_[p]) = fun i j => constantCoeff (T i j) := by
    funext i j
    have h2 := congrFun (hmem j) i
    simp only [L, M, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Pi.zero_apply] at h2
    simpa [sub_eq_zero] using h2
  exact ⟨H1, hH1, hH1G, hRep, hEq ▸ hΘ⟩

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator
