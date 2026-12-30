import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.BasisStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.StepStatements

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def existsDifferentiableBasisAtEveryPrime : Prop :=
  tateSenTraceCp p → unitDescentWeakBound → cyclotomicTateSenProjectionAtEveryPrime p →
  ∀ (I : Type) [Nonempty I] (H H' : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (g0 : baseGaloisGroup p) (l : ℕ) (Bt Bt'' : I → I → ℂ_[p]) (d : ℕ) (Q : Finset (baseGaloisGroup p))
    (b : Fin d → ℂ_[p]) (ep : ℝ),
    IsOpen (H : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H V → IsOpen (H' : Set (baseGaloisGroup p)) → H' ≤ H →
    (∀ x ∈ cyclotomicCharKer p, ∀ h ∈ H' ⊓ cyclotomicCharKer p, x * h * x⁻¹ ∈ H') → g0 ∈ H' → 5 ≤ l →
    ‖cyclotomicCharValue p g0 - 1‖ = (p : ℝ) ^ (-(l : ℤ)) →
    untiltBasisConclusion p H' V g0 Bt Bt'' Q b ep →
    ∃ (H'' : Subgroup (baseGaloisGroup p)) (F F' G : I → I → ℂ_[p]),
      H'' ≤ H' ∧ isDifferentiableBasis p H'' V F F' G ∧
      matrixSupNorm G ≤ (p : ℝ) ^ ((l : ℝ) + 4) ∧ matrixSupNorm F' ≤ p

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
