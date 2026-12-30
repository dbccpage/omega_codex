import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def isDifferentiableBasis {I : Type} (H'' : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (F F' G : I → I → ℂ_[p]) : Prop :=
  IsOpen (H'' : Set (baseGaloisGroup p)) ∧ isNullColMatrix F ∧ isNullColMatrix F' ∧ isNullColMatrix G ∧
  tsumMatrixMul F F' = infiniteIdentityMatrix ∧ tsumMatrixMul F' F = infiniteIdentityMatrix ∧
  (∀ σ ∈ H'', inertiaCyclotomicChar p σ = 1 → tsumMatrixMul (V σ) (fun i k => σ • F i k) = F) ∧
  Tendsto (fun σ => matrixSupNorm (fun i k => (cyclotomicCharCp p σ - 1)⁻¹ *
      (tsumMatrixMul (V σ) (fun i k => σ • F i k) i k - F i k) - G i k))
    (𝓝[{σ | σ ∈ H'' ∧ inertiaCyclotomicChar p σ ≠ 1}] 1) (𝓝 0)

def derivativeFromDiffBasis : Prop :=
  AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p →
  ∀ (I : Type) [Nonempty I] (H H'' : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (F F' G : I → I → ℂ_[p]),
    IsOpen (H : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H V → H'' ≤ H → isDifferentiableBasis p H'' V F F' G →
    isNullColMatrix (tsumMatrixMul G F') ∧ isSenDerivMatrix p H V (tsumMatrixMul G F')

def existsDifferentiableBasis : Prop :=
  tateSenTraceCp p → unitDescentWeakBound → cyclotomicTateSenProjection p →
  ∀ (I : Type) [Nonempty I] (H H' : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (g0 : baseGaloisGroup p) (l : ℕ) (Bt Bt'' : I → I → ℂ_[p]) (d : ℕ) (Q : Finset (baseGaloisGroup p))
    (b : Fin d → ℂ_[p]) (ep : ℝ),
    IsOpen (H : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H V → IsOpen (H' : Set (baseGaloisGroup p)) → H' ≤ H →
    (∀ x ∈ cyclotomicCharKer p, ∀ h ∈ H' ⊓ cyclotomicCharKer p, x * h * x⁻¹ ∈ H') → g0 ∈ H' → 3 ≤ l →
    ‖cyclotomicCharValue p g0 - 1‖ = (p : ℝ) ^ (-(l : ℤ)) →
    untiltBasisConclusion p H' V g0 Bt Bt'' Q b ep →
    ∃ (H'' : Subgroup (baseGaloisGroup p)) (F F' G : I → I → ℂ_[p]),
      H'' ≤ H' ∧ isDifferentiableBasis p H'' V F F' G ∧
      matrixSupNorm G ≤ (p : ℝ) ^ ((l : ℝ) + 2) ∧ matrixSupNorm F' ≤ p

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
