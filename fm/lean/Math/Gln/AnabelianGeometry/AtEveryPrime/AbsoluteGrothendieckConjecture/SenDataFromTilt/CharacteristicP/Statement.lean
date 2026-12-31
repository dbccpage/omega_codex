import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def tiltDecompletionProductBasisAtEveryPrime (_TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (I : Type) [Nonempty I] (H1 : Subgroup (baseGaloisGroup p)) (U : baseGaloisGroup p → I → I → Cb)
    (B B' : I → I → Cb) (d : ℕ) (e : Fin (d + 1) → Cb) (ep : ℝ) (m u : ℕ) (γ : baseGaloisGroup p),
    IsOpen (H1 : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H1 U →
    (∀ σ ∈ H1, matrixSupNorm (U σ - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(4 : ℤ))) →
    isNullColMatrix B → isNullColMatrix B' → tsumMatrixMul B B' = infiniteIdentityMatrix → tsumMatrixMul B' B = infiniteIdentityMatrix →
    matrixSupNorm (B - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(3 : ℤ)) →
    (∀ τ ∈ H1 ⊓ cyclotomicCharKer p, tsumMatrixMul (U τ) (fun i j => τ • B i j) = B) →
    e 0 = 1 → (∀ i, ‖e i‖ ≤ 1 ∧ isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) (e i)) → 0 ≤ ep → ep < 1 / 8 →
    (∀ x : Cb, isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) x →
      ∃ a : Fin (d + 1) → Cb, (∀ i, a i ∈ tiltKerChiFixed p) ∧ x = ∑ i, a i * e i ∧
        ∀ i, ‖a i‖ ≤ (p : ℝ) ^ ep * ‖x‖) →
    γ ∈ H1 → 3 ≤ m → ¬ p ∣ u → cyclotomicCharPadicInt₂ p γ = ((1 + p ^ m * u : ℕ) : ℤ_[p]) →
    (∀ i, ‖γ • e i - e i‖ ≤ (p : ℝ) ^ (-(3 : ℤ))) →
    ∃ (B2 B2' : I → I → Cb) (e' : Fin (d + 1) → Cb),
      isNullColMatrix B2 ∧ isNullColMatrix B2' ∧ tsumMatrixMul B2 B2' = infiniteIdentityMatrix ∧ tsumMatrixMul B2' B2 = infiniteIdentityMatrix ∧
      matrixSupNorm (B2 - infiniteIdentityMatrix) < 1 ∧ matrixSupNorm (B2' - infiniteIdentityMatrix) < 1 ∧
      (∀ τ ∈ H1 ⊓ cyclotomicCharKer p, tsumMatrixMul (U τ) (fun i j => τ • B2 i j) = B2) ∧
      (∀ k : ℕ, matrixSupNorm (tsumMatrixMul B2' (tsumMatrixMul (U (γ ^ (p ^ k)))
        (fun i j => γ ^ (p ^ k) • B2 i j)) - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))) ∧
      (∀ i, ‖e' i‖ ≤ 1 ∧ isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) (e' i)) ∧
      (∀ Q : Finset (baseGaloisGroup p), (∀ q ∈ Q, q ∈ cyclotomicCharKer p) →
        ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e' i * e' j)).det‖ =
          ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e i * e j)).det‖) ∧
      ∀ (k : ℕ) (i : Fin (d + 1)), ‖γ ^ (p ^ k) • e' i - e' i‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
