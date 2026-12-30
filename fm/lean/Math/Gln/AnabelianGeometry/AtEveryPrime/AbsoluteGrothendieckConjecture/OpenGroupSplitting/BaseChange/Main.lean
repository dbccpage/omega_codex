import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.MatrixIdentityKey
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenBaseChangeStatements

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ps_E_atEveryPrime : DerivationBaseChangeCompatAtEveryPrime p := by
  intro hp d e d' e' act act' c up c' up' hHT hHT' σ0 κ M H hC hI th0 u th' u' hL hL' f
  rw [ps_R_eq, ps_R_eq]
  have hT : ∀ i, ps_R σ0 M ((1 + X i) * (∑ j, C (c j (Pi.single i 1)) * th0 j) *
      pderiv (R := ℂ_[p]) i f) = ∑ k, (1 + X k) * (∑ j, C (c' j (Pi.single k 1)) * th' j) *
        (ps_R σ0 M (pderiv (R := ℂ_[p]) i f) * pderiv (R := ℂ_[p]) k (ps_phi M i)) := by
    intro i
    rw [map_mul, map_mul, logHodgeTate_baseChange_key_identity_atEveryPrime hp hHT hHT' hC hI hL hL', map_add, map_one, ps_R_X]
    have e1 : ∀ k, (1 + X k) * (∑ j, C (c' j (Pi.single k 1)) * th' j) *
        (ps_R σ0 M (pderiv (R := ℂ_[p]) i f) * pderiv (R := ℂ_[p]) k (ps_phi M i)) =
        (∑ j, C (c' j (Pi.single k 1)) * th' j) * ps_R σ0 M (pderiv (R := ℂ_[p]) i f) *
          ((1 + X k) * pderiv (R := ℂ_[p]) k (ps_phi M i)) := fun k => by ring
    simp_rw [e1, ps_th_phi]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [senDerivation₂]
  rw [map_sum, Finset.sum_congr rfl fun i _ => hT i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ps_chain]
  exact (Finset.mul_sum _ _ _).symm

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
