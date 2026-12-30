import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound
variable (p : ℕ) [Fact p.Prime]

def oneCuspWeightZeroNotSpanningAtEveryPrime : Prop := AbsoluteGrothendieck.SenSplittingMarkedGroup.TateTwistNoInvariantsAtEveryPrime p → ∀ (H1 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V]
    [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    (ρ : H1 →* MulAut V) (g : ℕ) (α β : Fin g → V) (y : Fin 1 → V), MarkedGaloisHypothesesAtEveryPrime p H1 V ρ α β y →
    ∀ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H1 →
    (∀ φ : V → ℂ_[p], Continuous φ → (∀ u v, φ (u * v) = φ u + φ v) →
      φ ∈ Submodule.span ℂ_[p] {ψ : V → ℂ_[p] | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧
        ∀ σ : H1, (σ : padicInertiaSubgroup p) ∈ H → ∀ v, ψ (ρ σ v) = (σ : padicInertiaSubgroup p) • ψ v}) → False

end AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence
