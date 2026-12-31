import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.StableSubspaceFixedVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing


namespace AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tate_eq_zero_of_weight_ne_zero_atEveryPrime (hp : 2 ≤ p) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {k : ℤ}
    (hk : k ≠ 0) {z : ℂ_[p]} (hz : ∀ σ ∈ H, cyclotomicCharPow p σ k * (σ • z) = z) : z = 0 :=
  AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds_atEveryPrime (by omega) H k z hH hk hz

end

end AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
