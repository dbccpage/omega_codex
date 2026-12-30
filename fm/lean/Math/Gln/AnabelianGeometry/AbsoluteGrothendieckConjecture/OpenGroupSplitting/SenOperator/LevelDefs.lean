import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.Statements

noncomputable section

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries

variable (p : ℕ) [Fact p.Prime]

def inertiaCongruenceLevelSet {h : ℕ} (act : OpenInertiaAction p h) (n : ℕ) :
    Set (padicInertiaSubgroup p) :=
  {σ | isOneModPow p n (inertiaCyclotomicCharVal p σ) ∧
    ∀ i j, (p : ℤ_[p]) ^ n ∣ openActionMatrixEntry p act σ i j - if i = j then 1 else 0}

def translatedActionSeries {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p)
    (z : Fin h → ℂ_[p]) (i : Fin h) : MvPowerSeries (Fin h) ℂ_[p] :=
  taylorShift p z (openActionSubst p act σ (X i)) - C (z i)

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
