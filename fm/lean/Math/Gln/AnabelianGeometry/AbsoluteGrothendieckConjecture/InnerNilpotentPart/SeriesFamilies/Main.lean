import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SeriesFamilies.CorrectedMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SeriesFamilies.DirectionalMinors

namespace AbsoluteGrothendieck.InnerNilpotentPart.SeriesFamilies
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem analyticStep_of_hz_of_nq_of_minors (hT : TaylorSeriesAtTorsionPoint p) (hD : PowerSeriesDivisionStep p) (hG : LogarithmProperties p) (hL : LiftExists p) (hN : GaussNormAlgebraBounds p)
    (hH : ProportionalGridVectorIsMultiple p) (hU : AugmentationIdealGenerators p) (hQ : AdjacentLevelsCloseAtOne p) (hM : MinimalOrMinorStatement) (hE : LeadingFormAtProjector p) : MatrixFamilyRankLeTwo p := by
  intro g h A rh P D s q π C hh hC hs hA hrh hform hcomp hP hrk hA0 hD0 hcol hkill
  obtain ⟨A', hA'⟩ : ∃ A' : Matrix (Fin h) (Fin h) (tateSeriesFamily p h),
      A' = Matrix.of fun i j k => ⟨A k i j, (hA k i j).1⟩ := ⟨_, rfl⟩
  obtain ⟨r, hr'⟩ : ∃ r : Fin h → tateSeriesFamily p h, r = fun i k => ⟨rh i, (hrh k i).1⟩ := ⟨_, rfl⟩
  have eA : ∀ k z (hz : isLevelTorsionPoint p k z), A'.map (seriesFamilyEval hz) = seriesMatrixEval p z (A k) := fun k z hz => by
    rw [hA']; rfl
  have dA : ∀ k z (hz : isLevelTorsionPoint p k z) y i j, seriesFamilyDeriv hz y (A' i j) = seriesMatrixEval p z (directionalDerivationMatrix p y (A k)) i j :=
    fun k z hz y i j => by rw [hA']; rfl
  have er : ∀ k z (hz : isLevelTorsionPoint p k z) i, seriesFamilyEval hz (r i) = seriesVectorEval p z rh i := fun k z hz i => by
    rw [hr']; rfl
  have dr : ∀ k z (hz : isLevelTorsionPoint p k z) y i, seriesFamilyDeriv hz y (r i) = seriesVectorEval p z (directionalDerivationVector p y rh) i :=
    fun k z hz y i => by rw [hr']; rfl
  have hr : hasStandardGridForm r s q π := ⟨hs, fun k z hz i => (er k z hz i).trans (hform k z hz i)⟩
  have hAO : ∀ i j, seriesFamilyHasOrder 1 (A' i j) := fun i j => ⟨C, hC, fun k => by rw [hA', one_mul]; exact hA k i j⟩
  have hrO : ∀ i, seriesFamilyHasOrder 0 (r i) := fun i => ⟨C, hC, fun k => by
    rw [hr', zero_mul, pow_zero, mul_one]; exact hrh k i⟩
  have hPP : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, mul_sub, mul_one, hP, sub_self, sub_zero]
  obtain ⟨β, φ, hβ, hb, hφ⟩ := exists_thirdOrderCoefficients hD hN hH hQ hh hr hAO
    (fun k z hz => ⟨by rw [eA, eA, hcomp k z hz], fun i => by rw [er, er]⟩) (fun k z hz j => by
      rw [eA]
      unfold mulOneSubSq
      by_cases h0 : z = 0
      · subst h0
        refine ⟨0, fun i => ?_⟩
        rw [hA0, sub_sub_cancel, pow_two, hP, sub_mul, one_mul, hP, sub_self, zero_mul]; rfl
      · obtain ⟨b, hb⟩ := (hcol k z hz h0).2 (Pi.single j 1)
        refine ⟨b, fun i => ?_⟩
        have := congrFun hb i
        rw [er]
        simpa using this)
  refine ⟨φ, fun y hyP => ?_⟩
  by_cases hy : y = 0
  · have z0 : ∀ f : MvPowerSeries (Fin h) ℂ_[p], evalCpPowerSeries p 0 (directionalDerivation p y f) = 0 := fun f => by
      simp [hy, directionalDerivation, evalCpPowerSeries_zero]
    have h1 : D y = 0 := by
      rw [← neg_eq_zero, ← hD0 0 y]; ext i j; exact z0 _
    have h2 : seriesVectorEval p 0 (directionalDerivationVector p y rh) = 0 := funext fun i => z0 _
    rw [h1, h2]
    simp
  obtain ⟨x, hx⟩ : ∃ x, x = seriesVectorEval p 0 (directionalDerivationVector p y rh) := ⟨_, rfl⟩
  rw [← hx]
  obtain ⟨M, hMO, hMg, hMv, hM0⟩ := correctedMatrix_jets_of_rank_sq_le (g := g) (x := x) hD hG hL hN hU hr hrO hAO hy hβ hb hφ
    (fun k j => by rw [dr, hx]) (fun k z hz => by
      rw [eA]
      by_cases h0 : z = 0
      · subst h0
        rw [hA0, pow_two, hPP, hrk]
      · exact (hcol k z hz h0).1) (fun k z hz i => by
      have h1 := congrFun (hkill k z hz).1 i
      have h2 := congrFun ((hkill k z hz).2 y hyP) i
      have eA' : ∀ i j, seriesFamilyEval hz (A' i j) = seriesMatrixEval p z (A k) i j := fun i j => congrFun (congrFun (eA k z hz) i) j
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, seriesFamilyDeriv_mul, eA', dA, er, dr, Finset.sum_add_distrib]
      exact ⟨h1, h2⟩)
  obtain ⟨N, hN'⟩ : ∃ N : (Fin h → ℂ_[p]) → Fin h → Fin h → ℂ_[p], N = fun b i j =>
    -D y i j + (∑ l, b l * x l) * (1 : Matrix (Fin h) (Fin h) ℂ_[p]) i j - x i * b j := ⟨_, rfl⟩
  have hNc : Continuous N := by rw [hN']; fun_prop
  have key := hE.1 ℂ_[p] h g P (Matrix.of (N φ)) hP hrk fun I J hI hJ => by
    have t1 := tendsto_leadingForm_sortedMinor_zero hT hD hM hr y M hMO hMg hMv I J hI hJ
    have t2 := (((hE.2 h (g + 3) 3 (1 - P) I J).comp hNc).tendsto φ).comp (tendsto_pi_nhds.2 hφ)
    refine tendsto_nhds_unique t2 (t1.congr fun k => ?_)
    have e : M.map (seriesFamilyDeriv (isLevelTorsionPoint_zero h k) y) = Matrix.of (N fun j => ∑ a, β j k a) := by
      ext i j
      rw [Matrix.map_apply, (hM0 k).2, dA, hD0, hN']; rfl
    rw [(hM0 k).1, eA, hA0, e]; rfl
  have e : D y + vecMulVec x φ - (φ ⬝ᵥ x) • (1 : Matrix (Fin h) (Fin h) ℂ_[p]) = -Matrix.of (N φ) := by
    ext i j
    simp only [hN', Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.of_apply,
      vecMulVec_apply, dotProduct, smul_eq_mul]
    ring
  rw [e, Matrix.mul_neg, Matrix.neg_mul, ← mul_neg_one]
  exact (rank_mul_le_left _ _).trans key

end
end AbsoluteGrothendieck.InnerNilpotentPart.SeriesFamilies
