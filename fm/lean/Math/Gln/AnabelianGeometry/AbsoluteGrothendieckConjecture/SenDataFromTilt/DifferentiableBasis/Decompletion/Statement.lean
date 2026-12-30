import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def decompletionFrameVec {I : Type} {d : ℕ} (b : Fin d → ℂ_[p]) (F0 : I → I → ℂ_[p])
    (X : (Fin d × I) → (Fin d × I) → ℂ_[p]) (j : Fin d × I) : I → ℂ_[p] :=
  fun i => ∑' j' : Fin d × I, (infiniteIdentityMatrix j' j + X j' j) * (b j'.1 * F0 i j'.2)

def decompletionProductFamily : Prop :=
  unitDescentWeakBound → cyclotomicTateSenProjection p →
  ∀ (I : Type) [Nonempty I] (H H' : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (g0 : baseGaloisGroup p) (l : ℕ) (F0 F0' : I → I → ℂ_[p]) (d : ℕ) (Q : Finset (baseGaloisGroup p))
    (b : Fin d → ℂ_[p]) (ep : ℝ),
    IsOpen (H : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H V → IsOpen (H' : Set (baseGaloisGroup p)) → H' ≤ H →
    (∀ x ∈ cyclotomicCharKer p, ∀ h ∈ H' ⊓ cyclotomicCharKer p, x * h * x⁻¹ ∈ H') → g0 ∈ H' → 3 ≤ l →
    ‖cyclotomicCharValue p g0 - 1‖ = (p : ℝ) ^ (-(l : ℤ)) →
    isNullColMatrix F0 → isNullColMatrix F0' → tsumMatrixMul F0 F0' = infiniteIdentityMatrix → tsumMatrixMul F0' F0 = infiniteIdentityMatrix →
    (∀ i k, ‖F0 i k‖ ≤ 1) → (∀ i k, ‖F0' i k‖ ≤ 1) →
    (∀ τ ∈ H' ⊓ cyclotomicCharKer p, tsumMatrixMul (V τ) (fun i k => τ • F0 i k) = F0) →
    matrixSupNorm (tsumMatrixMul F0' (tsumMatrixMul (V g0) (fun i k => g0 • F0 i k)) - infiniteIdentityMatrix) ≤
      (p : ℝ) ^ (ep - 1) →
    isCosetRepresentatives p H' Q → Q.card = d →
    (∀ i, ‖b i‖ ≤ 1 ∧ isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (b i) ∧ ‖g0 • b i - b i‖ ≤ (p : ℝ)⁻¹) →
    0 ≤ ep → ep < 1 / 8 →
    (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (b i * b j)).det‖ →
    ∃ X Y : (Fin d × I) → (Fin d × I) → ℂ_[p],
      isNullColMatrix X ∧ matrixSupNorm X ≤ (p : ℝ) ^ (-(1 / 8 : ℝ)) ∧
      isNullColMatrix Y ∧ matrixSupNorm (Y - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      (∀ j j', Y j j' ∈ cyclotomicLevelClosure p l) ∧
      (∀ j, semilinearMatrixAction p V g0 (decompletionFrameVec p b F0 X j) =
        fun i => ∑' j', Y j' j * decompletionFrameVec p b F0 X j' i) ∧
      ∀ τ ∈ H' ⊓ cyclotomicCharKer p, ∀ j,
        semilinearMatrixAction p V τ (decompletionFrameVec p b F0 X j) = decompletionFrameVec p b F0 X j

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
