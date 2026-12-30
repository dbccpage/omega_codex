import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.Frames

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def cyclotomicTwistRep {I : Type} (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (k : ℤ) :
    padicInertiaSubgroup p → Matrix I I ℤ_[p] :=
  fun σ => ((inertiaCyclotomicChar p σ ^ (-k) : ℤ_[p]ˣ) : ℤ_[p]) • U σ

def subIntScalarMatrix {I : Type} [DecidableEq I] (Θ : I → I → ℂ_[p]) (k : ℤ) : I → I → ℂ_[p] :=
  fun i j => Θ i j - if i = j then (k : ℂ_[p]) else 0

def kerSpannedByInvariants {I : Type} (H1 : Subgroup (padicInertiaSubgroup p)) (V : padicInertiaSubgroup p → I → I → ℂ_[p])
    (Θ : I → I → ℂ_[p]) : Prop :=
  ∃ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H1 ∧
    ∀ v : I → ℂ_[p], infiniteMatrixMulVec p Θ v = 0 →
      ∃ (m : ℕ) (y : Fin m → I → ℂ_[p]) (t : Fin m → ℂ_[p]),
        (∀ l, ∀ σ ∈ H', semilinearMatrixAction p V σ (y l) = y l) ∧ v = ∑ l, t l • y l

def derivOfCyclotomicTwist : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (Hr H1 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]) (k : ℤ),
    IsOpen (H1 : Set (padicInertiaSubgroup p)) → H1 ≤ Hr → isContinuousPadicRep p Hr U →
    isSenDerivMatrix p H1 (repMatrixComplexPadic p U) Θ →
      isContinuousPadicRep p Hr (cyclotomicTwistRep p U k) ∧
        isSenDerivMatrix p H1 (repMatrixComplexPadic p (cyclotomicTwistRep p U k)) (subIntScalarMatrix p Θ k)

def senKernelLemma : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (Hr H1 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]),
    p ≠ 2 → IsOpen (H1 : Set (padicInertiaSubgroup p)) → H1 ≤ Hr → isContinuousPadicRep p Hr U →
    isSenDerivMatrix p H1 (repMatrixComplexPadic p U) Θ → kerSpannedByInvariants p H1 (repMatrixComplexPadic p U) Θ

def existsFramesAtEveryLevel : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (Hr : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]), p ≠ 2 → IsOpen (Hr : Set (padicInertiaSubgroup p)) →
    isContinuousPadicRep p Hr U →
      ∃ (H' : Subgroup (padicInertiaSubgroup p)) (c : ℕ), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ Hr ∧
        ∀ n : ℕ, AbsoluteGrothendieck.MultivariableSenOperator.TA.hasFrameAtLevel H' (repMatrixComplexPadic p U) (n + c)

def derivCommutesWithAction : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (Hr H1 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]),
    IsOpen (H1 : Set (padicInertiaSubgroup p)) → H1 ≤ Hr → isContinuousPadicRep p Hr U →
    isSenDerivMatrix p H1 (repMatrixComplexPadic p U) Θ → ∀ σ ∈ H1, ∀ v : I → ℂ_[p],
      semilinearMatrixAction p (repMatrixComplexPadic p U) σ (infiniteMatrixMulVec p Θ v) =
        infiniteMatrixMulVec p Θ (semilinearMatrixAction p (repMatrixComplexPadic p U) σ v)

def logStableImpPowStable : Prop :=
  ∀ (J : Type) [Fintype J] [Nonempty J] (Y1 Λ : AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices.nullColMatrix ℂ_[p] J), p ≠ 2 →
    ‖Y1 - 1‖ ≤ (p : ℝ)⁻¹ →
    Tendsto (fun a : ℤ_[p] => ‖AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices.nullColScalarMatrix (((a : ℚ_[p]) : ℂ_[p]))⁻¹ *
      (AbsoluteGrothendieck.SenDataFromTilt.Claim.matrixPadicPow p Y1 a - 1) - Λ‖) (𝓝[≠] 0) (𝓝 0) →
    ∀ S : Submodule ℂ_[p] (J → ℂ_[p]), (∀ c ∈ S, infiniteMatrixMulVec p Λ.1 c ∈ S) →
      ∀ c : J → ℂ_[p], infiniteMatrixMulVec p Λ.1 c ∈ S → ∀ a : ℤ_[p],
        infiniteMatrixMulVec p (AbsoluteGrothendieck.SenDataFromTilt.Claim.matrixPadicPow p Y1 a).1 c - c ∈ S

def stableSubspaceSpannedByFixed : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (G : Subgroup (padicInertiaSubgroup p))
    (S : Submodule ℂ_[p] (J → ℂ_[p])),
    (∀ σ ∈ G, ∀ c ∈ S, (fun j => σ • c j) ∈ S) → ∀ c ∈ S,
      ∃ (m : ℕ) (y : Fin m → J → ℂ_[p]) (t : Fin m → ℂ_[p]),
        (∀ l, y l ∈ S ∧ ∀ σ ∈ G, ∀ j, σ • y l j = y l j) ∧ c = ∑ l, t l • y l

def senKernelLemmaOfFrame : Prop :=
  derivCommutesWithAction p → logStableImpPowStable p → stableSubspaceSpannedByFixed p →
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (Hr H1 H' : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]) (L : ℕ),
    p ≠ 2 → IsOpen (H1 : Set (padicInertiaSubgroup p)) → H1 ≤ Hr → isContinuousPadicRep p Hr U →
    isSenDerivMatrix p H1 (repMatrixComplexPadic p U) Θ → IsOpen (H' : Set (padicInertiaSubgroup p)) → H' ≤ H1 →
    AbsoluteGrothendieck.MultivariableSenOperator.TA.hasFrameAtLevel H' (repMatrixComplexPadic p U) L → kerSpannedByInvariants p H1 (repMatrixComplexPadic p U) Θ

def senConverseOfKernelInvariants : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (Hr H1 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]),
    p ≠ 2 → IsOpen (H1 : Set (padicInertiaSubgroup p)) → H1 ≤ Hr → isContinuousPadicRep p Hr U →
    isSenDerivMatrix p H1 (repMatrixComplexPadic p U) Θ → isDiagonalisableIntEigen p Θ →
    (∀ k : ℤ, kerSpannedByInvariants p H1 (repMatrixComplexPadic p (cyclotomicTwistRep p U k)) (subIntScalarMatrix p Θ k)) →
    ∃ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H1 ∧
      ∃ (m : ℕ) (c : Fin m → I → ℂ_[p]) (k : Fin m → ℤ),
        (∀ l, ∀ σ ∈ H', ∀ j', ∑ j, c l j * repMatrixComplexPadic p U σ j j' =
          cyclotomicCharPow p σ (k l) * (σ • c l j')) ∧
        ∀ d : I → ℂ_[p], ∃ t : Fin m → ℂ_[p], d = ∑ l, t l • c l

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
