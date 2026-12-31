import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Statement

noncomputable section

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries

variable (p : ℕ) [Fact p.Prime]

def torsionIdentityTheorem : Prop :=
  ∀ (h : ℕ) (g : padicIntMvPowerSeries p h), (∀ (n : ℕ) (z : Fin h → ℂ_[p]), isTorsionPointOfLevel p n z →
    padicSeriesTaylorCoeff p z g 0 = 0) → g = 0

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
