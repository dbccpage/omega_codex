import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

def tiltRadiiCofinalAtEveryPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 2 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb),
    0 < ‖TD.eps 0 - 1‖ ∧ ‖TD.eps 0 - 1‖ < 1 ∧
    (∀ n : ℕ, ‖sharpRadiusElement p TD (TD.eps 0 - 1) n‖ = torsionPointRadius p n) ∧
    (∀ n : ℕ, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n ≤ torsionPointRadius p n) ∧
    (∀ n : ℕ, torsionPointRadius p n ∈ admissibleNormRadii ℂ_[p] p) ∧
    (∀ n m : ℕ, n ≤ m → torsionPointRadius p n ≤ torsionPointRadius p m) ∧
    ∀ r ∈ admissibleNormRadii ℂ_[p] p, ∃ n : ℕ, r ≤ torsionPointRadius p n

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
