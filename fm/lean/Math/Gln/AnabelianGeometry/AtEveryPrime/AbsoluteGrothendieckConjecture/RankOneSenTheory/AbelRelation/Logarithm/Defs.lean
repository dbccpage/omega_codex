import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Logarithm.Defs

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem exists_isFrobeniusLog_atEveryPrime (hp : 2 ≤ p) (c : padicIntMvPowerSeries p h) (hc : IsUnit c) : ∃ ν, isFrobeniusLog p c ν := by
  obtain ⟨w, hw⟩ := pow_sub_seriesFrobenius_dvd c
  have hu := isUnit_seriesFrobenius hc
  set y : padicIntMvPowerSeries p h := w * ↑(hu.unit⁻¹) with hy
  obtain ⟨ν, hν⟩ := isScaledLog_ex y
  refine ⟨ν, y, ?_, hν⟩
  have h1 : seriesFrobenius p c * ↑(hu.unit⁻¹) = 1 := hu.mul_val_inv
  have h2 : c ^ p = seriesFrobenius p c + C (p : ℤ_[p]) * w := by rw [← hw]; ring
  rw [h2, hy]
  linear_combination (-(C (p : ℤ_[p]) * w)) * h1

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
