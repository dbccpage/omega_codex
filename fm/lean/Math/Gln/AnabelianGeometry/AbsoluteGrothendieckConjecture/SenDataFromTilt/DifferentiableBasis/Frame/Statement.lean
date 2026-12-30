import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Decompletion.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.BasisStatement

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def existsIntegralFixedBasis : Prop :=
  tateSenTraceCp p →
  ∀ (I : Type) [Nonempty I] (H H' : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (g0 : baseGaloisGroup p) (Bt Bt'' : I → I → ℂ_[p]) (d : ℕ) (Q : Finset (baseGaloisGroup p))
    (b : Fin d → ℂ_[p]) (ep : ℝ),
    IsOpen (H : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H V → IsOpen (H' : Set (baseGaloisGroup p)) → H' ≤ H →
    g0 ∈ H' → untiltBasisConclusion p H' V g0 Bt Bt'' Q b ep →
    ∃ F0 F0' : I → I → ℂ_[p], isNullColMatrix F0 ∧ isNullColMatrix F0' ∧
      tsumMatrixMul F0 F0' = infiniteIdentityMatrix ∧ tsumMatrixMul F0' F0 = infiniteIdentityMatrix ∧
      (∀ i k, ‖F0 i k‖ ≤ 1) ∧ (∀ i k, ‖F0' i k‖ ≤ 1) ∧
      (∀ τ ∈ H' ⊓ cyclotomicCharKer p, tsumMatrixMul (V τ) (fun i k => τ • F0 i k) = F0) ∧
      matrixSupNorm (tsumMatrixMul F0' (tsumMatrixMul (V g0) (fun i k => g0 • F0 i k)) - infiniteIdentityMatrix) ≤
        (p : ℝ) ^ ((1 / 16 : ℝ) - 1)

def frameColumnsInvertible : Prop :=
  ∀ (I : Type) [Nonempty I] (d : ℕ) (Q : Finset (baseGaloisGroup p)) (b : Fin d → ℂ_[p]) (ep : ℝ)
    (F0 F0' : I → I → ℂ_[p]) (X : (Fin d × I) → (Fin d × I) → ℂ_[p]),
    0 < d → isNullColMatrix F0 → isNullColMatrix F0' → tsumMatrixMul F0 F0' = infiniteIdentityMatrix →
    tsumMatrixMul F0' F0 = infiniteIdentityMatrix → (∀ i k, ‖F0 i k‖ ≤ 1) → (∀ i k, ‖F0' i k‖ ≤ 1) →
    isNullColMatrix X → matrixSupNorm X ≤ (p : ℝ) ^ (-(1 / 8 : ℝ)) → (∀ i, ‖b i‖ ≤ 1) →
    0 ≤ ep → ep < 1 / 8 →
    (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (b i * b j)).det‖ →
    ∃ (i0 : Fin d) (F' : I → I → ℂ_[p]),
      isNullColMatrix (fun i k => decompletionFrameVec p b F0 X (i0, k) i) ∧ isNullColMatrix F' ∧
      tsumMatrixMul (fun i k => decompletionFrameVec p b F0 X (i0, k) i) F' = infiniteIdentityMatrix ∧
      tsumMatrixMul F' (fun i k => decompletionFrameVec p b F0 X (i0, k) i) = infiniteIdentityMatrix ∧
      matrixSupNorm F' ≤ p

def frameUniformDerivative : Prop :=
  ∀ (I : Type) [Nonempty I] (H H' : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (g0 : baseGaloisGroup p) (l d : ℕ) (b : Fin d → ℂ_[p]) (F0 : I → I → ℂ_[p])
    (X Y : (Fin d × I) → (Fin d × I) → ℂ_[p]),
    IsOpen (H : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H V → IsOpen (H' : Set (baseGaloisGroup p)) → H' ≤ H →
    g0 ∈ H' → 3 ≤ l → ‖cyclotomicCharValue p g0 - 1‖ = (p : ℝ) ^ (-(l : ℤ)) →
    isNullColMatrix F0 → (∀ i k, ‖F0 i k‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) →
    isNullColMatrix X → matrixSupNorm X ≤ (p : ℝ) ^ (-(1 / 8 : ℝ)) →
    isNullColMatrix Y → matrixSupNorm (Y - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) →
    (∀ j j', Y j j' ∈ cyclotomicLevelClosure p l) →
    (∀ j, semilinearMatrixAction p V g0 (decompletionFrameVec p b F0 X j) =
      fun i => ∑' j', Y j' j * decompletionFrameVec p b F0 X j' i) →
    (∀ τ ∈ H' ⊓ cyclotomicCharKer p, ∀ j,
      semilinearMatrixAction p V τ (decompletionFrameVec p b F0 X j) = decompletionFrameVec p b F0 X j) →
    ∃ (H'' : Subgroup (baseGaloisGroup p)) (Θ : (Fin d × I) → (Fin d × I) → ℂ_[p]),
      IsOpen (H'' : Set (baseGaloisGroup p)) ∧ H'' ≤ H' ∧ isNullColMatrix Θ ∧
      (∀ j j', ‖Θ j j'‖ ≤ (p : ℝ) ^ ((l : ℝ) + 1)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ σ in 𝓝[{σ | σ ∈ H'' ∧ inertiaCyclotomicChar p σ ≠ 1}] 1, ∀ j i,
        ‖(cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ (decompletionFrameVec p b F0 X j) i -
            decompletionFrameVec p b F0 X j i) -
          ∑' j', Θ j' j * decompletionFrameVec p b F0 X j' i‖ ≤ ε

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
