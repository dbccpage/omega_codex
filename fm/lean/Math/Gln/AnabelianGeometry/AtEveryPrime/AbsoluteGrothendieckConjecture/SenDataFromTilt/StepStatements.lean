import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.StepStatements

namespace AbsoluteGrothendieck.SenDataFromTilt.Arch
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def cyclotomicTateSenProjectionAtEveryPrime : Prop :=
  ∀ (l : ℕ) (γ : baseGaloisGroup p), 2 ≤ l → ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(l : ℤ)) →
    ∃ R : ℂ_[p] →+ ℂ_[p],
      (∀ x ∈ cyclotomicTowerClosure p, R x ∈ cyclotomicLevelClosure p l) ∧ (∀ x ∈ cyclotomicLevelClosure p l, R x = x) ∧
      (∀ x ∈ cyclotomicTowerClosure p, R (γ • x) = γ • R x) ∧
      (∀ x ∈ cyclotomicTowerClosure p, ‖R x‖ ≤ (p : ℝ) ^ (1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1))) * ‖x‖) ∧
      ∀ x ∈ cyclotomicTowerClosure p, ∃ V ∈ cyclotomicTowerClosure p, x - R x = V - γ • V ∧
        ‖V‖ ≤ (p : ℝ) ^ (1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1))) *
          ((p : ℝ) ^ (1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1))) * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) *
            ‖x‖

section Transfer
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def untiltTransferAtEveryPrime (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (I : Type) [Nonempty I] (H : Subgroup (baseGaloisGroup p)) (Ub : baseGaloisGroup p → I → I → Cb)
    (Un : ℕ → baseGaloisGroup p → I → I → ℂ_[p]),
    IsOpen (H : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H Ub → (∀ n, isIntegralContinuousCocycle p H (Un n)) →
    (∀ n, ∀ σ ∈ H, ∀ i j, ‖Un n σ i j -
      TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (Ub σ i j))‖ ≤ (p : ℝ)⁻¹) →
    ∀ (H' : Subgroup (baseGaloisGroup p)) (γ : baseGaloisGroup p) (m c' : ℕ) (B B' : I → I → Cb)
      (d : ℕ) (Q : Finset (baseGaloisGroup p)) (e' : Fin d → Cb) (ep : ℝ),
    IsOpen (H' : Set (baseGaloisGroup p)) → H' ≤ H → γ ∈ H' → 2 ≤ m →
    ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(m : ℤ)) →
    (∀ σ ∈ H', ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))) →
    isNullColMatrix B → isNullColMatrix B' → tsumMatrixMul B B' = infiniteIdentityMatrix → tsumMatrixMul B' B = infiniteIdentityMatrix →
    matrixSupNorm (B - infiniteIdentityMatrix) < 1 → matrixSupNorm (B' - infiniteIdentityMatrix) < 1 →
    (∀ σ ∈ H', inertiaCyclotomicChar p σ = 1 → tsumMatrixMul (Ub σ) (fun i j => σ • B i j) = B) →
    (∀ k : ℕ, matrixSupNorm (tsumMatrixMul B' (tsumMatrixMul (Ub (γ ^ (p ^ (k + c'))))
      (fun i j => γ ^ (p ^ (k + c')) • B i j)) - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))) →
    (∀ g ∈ cyclotomicCharKer p, ∀ h ∈ H' ⊓ cyclotomicCharKer p, g * h * g⁻¹ ∈ H') →
    isCosetRepresentatives p H' Q → Q.card = d →
    (∀ i, ‖e' i‖ ≤ 1 ∧ isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (e' i)) → 0 ≤ ep → ep < 1 / 8 →
    (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e' i * e' j)).det‖ →
    (∀ (k : ℕ) (i : Fin d), ‖γ ^ (p ^ (k + c')) • e' i - e' i‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))) →
    ∀ n : ℕ, ∃ Bt'' : I → I → ℂ_[p],
      untiltBasisConclusion p H' (Un n) (γ ^ (p ^ (n + 2 + c')))
        (fun i j => TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (B i j))) Bt'' Q
        (fun i => TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (e' i))) ep

end Transfer

end

end AbsoluteGrothendieck.SenDataFromTilt.Arch
