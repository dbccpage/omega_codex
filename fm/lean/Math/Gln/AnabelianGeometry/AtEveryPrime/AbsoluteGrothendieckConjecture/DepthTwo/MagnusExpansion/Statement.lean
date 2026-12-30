import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def senConverseIntWeightsAtEveryPrime : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (Hr H1 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]),
    2 ≤ p → IsOpen (H1 : Set (padicInertiaSubgroup p)) → H1 ≤ Hr → isContinuousPadicRep p Hr U →
    isSenDerivMatrix p H1 (repMatrixComplexPadic p U) Θ → isDiagonalisableIntEigen p Θ →
    ∃ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H1 ∧
      ∃ (m : ℕ) (c : Fin m → I → ℂ_[p]) (k : Fin m → ℤ),
        (∀ l, ∀ σ ∈ H', ∀ j', ∑ j, c l j * repMatrixComplexPadic p U σ j j' =
          cyclotomicCharPow p σ (k l) * (σ • c l j')) ∧
        ∀ d : I → ℂ_[p], ∃ t : Fin m → ℂ_[p], d = ∑ l, t l • c l

def continuousRepHasDerivativeAtEveryPrime : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (Hr : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]), 2 ≤ p → IsOpen (Hr : Set (padicInertiaSubgroup p)) →
      isContinuousPadicRep p Hr U → ∃ Θ, isSenDerivMatrix p Hr (repMatrixComplexPadic p U) Θ

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
