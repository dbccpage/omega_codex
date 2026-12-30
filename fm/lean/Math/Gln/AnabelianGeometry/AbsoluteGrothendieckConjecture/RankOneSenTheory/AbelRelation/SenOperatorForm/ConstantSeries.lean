import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.SenOperatorForm.Derivations

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem const_of_logCoordDeriv_eq_zero : constOfLogCoordDerivZero p := by
  intro d e act c up f hHT hk
  classical
  set M := AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix c up with hM
  set N := AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrixInv c up with hN
  have hMN : M * N = 1 := AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix_mul_inv hHT
  have hdl : ∀ j, multiplicativeInvariantDeriv p j f = 0 := by
    intro j
    have h1 : ∑ k, C (N k j) * logCoordDeriv p c up k f = multiplicativeInvariantDeriv p j f := by
      simp only [logCoordDeriv, Finset.mul_sum, ← mul_assoc, ← map_mul]
      rw [Finset.sum_comm]
      calc ∑ i, ∑ k, C (N k j * M i k) * multiplicativeInvariantDeriv p i f
          = ∑ i, C ((M * N) i j) * multiplicativeInvariantDeriv p i f := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_mul, ← map_sum, Matrix.mul_apply]
            congr 2
            exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        _ = multiplicativeInvariantDeriv p j f := by
            rw [hMN]
            simp [Matrix.one_apply]
    rw [← h1]
    simp [hk]
  apply pderiv.ext
  · intro i
    rw [pderiv_C]
    have h := hdl i
    unfold multiplicativeInvariantDeriv at h
    rcases mul_eq_zero.mp h with h0 | h0
    · exfalso
      have := congrArg constantCoeff h0
      simp at this
    · exact h0
  · simp

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
