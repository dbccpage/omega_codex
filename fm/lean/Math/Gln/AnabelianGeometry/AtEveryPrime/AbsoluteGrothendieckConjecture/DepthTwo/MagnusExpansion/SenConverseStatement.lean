import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SenConverseStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.Frames

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def senKernelLemmaAtEveryPrime : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (Hr H1 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]),
    2 ≤ p → IsOpen (H1 : Set (padicInertiaSubgroup p)) → H1 ≤ Hr → isContinuousPadicRep p Hr U →
    isSenDerivMatrix p H1 (repMatrixComplexPadic p U) Θ → kerSpannedByInvariants p H1 (repMatrixComplexPadic p U) Θ

def existsFramesAtEveryLevelAtEveryPrime : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (Hr : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]), 2 ≤ p → IsOpen (Hr : Set (padicInertiaSubgroup p)) →
    isContinuousPadicRep p Hr U →
      ∃ (H' : Subgroup (padicInertiaSubgroup p)) (c : ℕ), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ Hr ∧
        ∀ n : ℕ, AbsoluteGrothendieck.MultivariableSenOperator.TA.hasFrameAtLevelAtEveryPrime H' (repMatrixComplexPadic p U) (n + c)

def logStableImpPowStableAtEveryPrime : Prop :=
  ∀ (J : Type) [Fintype J] [Nonempty J] (Y1 Λ : AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices.nullColMatrix ℂ_[p] J), 2 ≤ p →
    ‖Y1 - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹ →
    Tendsto (fun a : ℤ_[p] => ‖AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices.nullColScalarMatrix (((a : ℚ_[p]) : ℂ_[p]))⁻¹ *
      (AbsoluteGrothendieck.SenDataFromTilt.Claim.matrixPadicPow p Y1 a - 1) - Λ‖) (𝓝[≠] 0) (𝓝 0) →
    ∀ S : Submodule ℂ_[p] (J → ℂ_[p]), (∀ c ∈ S, infiniteMatrixMulVec p Λ.1 c ∈ S) →
      ∀ c : J → ℂ_[p], infiniteMatrixMulVec p Λ.1 c ∈ S → ∀ a : ℤ_[p],
        infiniteMatrixMulVec p (AbsoluteGrothendieck.SenDataFromTilt.Claim.matrixPadicPow p Y1 a).1 c - c ∈ S

def senKernelLemmaOfFrameAtEveryPrime : Prop :=
  derivCommutesWithAction p → logStableImpPowStableAtEveryPrime p → stableSubspaceSpannedByFixed p →
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (Hr H1 H' : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]) (L : ℕ),
    2 ≤ p → IsOpen (H1 : Set (padicInertiaSubgroup p)) → H1 ≤ Hr → isContinuousPadicRep p Hr U →
    isSenDerivMatrix p H1 (repMatrixComplexPadic p U) Θ → IsOpen (H' : Set (padicInertiaSubgroup p)) → H' ≤ H1 →
    AbsoluteGrothendieck.MultivariableSenOperator.TA.hasFrameAtLevelAtEveryPrime H' (repMatrixComplexPadic p U) L → kerSpannedByInvariants p H1 (repMatrixComplexPadic p U) Θ

def senConverseOfKernelInvariantsAtEveryPrime : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (Hr H1 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]),
    2 ≤ p → IsOpen (H1 : Set (padicInertiaSubgroup p)) → H1 ≤ Hr → isContinuousPadicRep p Hr U →
    isSenDerivMatrix p H1 (repMatrixComplexPadic p U) Θ → isDiagonalisableIntEigen p Θ →
    (∀ k : ℤ, kerSpannedByInvariants p H1 (repMatrixComplexPadic p (cyclotomicTwistRep p U k)) (subIntScalarMatrix p Θ k)) →
    ∃ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H1 ∧
      ∃ (m : ℕ) (c : Fin m → I → ℂ_[p]) (k : Fin m → ℤ),
        (∀ l, ∀ σ ∈ H', ∀ j', ∑ j, c l j * repMatrixComplexPadic p U σ j j' =
          cyclotomicCharPow p σ (k l) * (σ • c l j')) ∧
        ∀ d : I → ℂ_[p], ∃ t : Fin m → ℂ_[p], d = ∑ l, t l • c l

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
