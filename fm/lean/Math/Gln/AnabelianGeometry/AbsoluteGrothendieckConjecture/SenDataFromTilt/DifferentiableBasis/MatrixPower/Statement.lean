import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.BoundedMatrices.MatrixAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.BoundedMatrices.Descent

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def matrixPadicPow {J : Type} [Nonempty J] (Y : nullColMatrix ℂ_[p] J) (a : ℤ_[p]) : nullColMatrix ℂ_[p] J :=
  ∑' k : ℕ, nullColScalarMatrix (((Ring.choose a k : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) * (Y - 1) ^ k

def padicIntBinomialPow (u a : ℤ_[p]) : ℤ_[p] := ∑' k : ℕ, Ring.choose a k * (u - 1) ^ k

def matrixPadicPowProps : Prop :=
  ∀ (J : Type) [Nonempty J] (Y : nullColMatrix ℂ_[p] J), ‖Y - 1‖ ≤ (p : ℝ)⁻¹ →
    (∀ n : ℕ, matrixPadicPow p Y (n : ℤ_[p]) = Y ^ n) ∧
    (∀ a b : ℤ_[p], matrixPadicPow p Y (a + b) = matrixPadicPow p Y a * matrixPadicPow p Y b) ∧
    Continuous (matrixPadicPow p Y) ∧
    (∀ a : ℤ_[p], ‖matrixPadicPow p Y a - 1‖ ≤ ‖Y - 1‖) ∧
    ∃ Λ : nullColMatrix ℂ_[p] J, ‖Λ‖ ≤ ‖Y - 1‖ ∧
      Tendsto (fun a : ℤ_[p] => ‖nullColScalarMatrix (((a : ℚ_[p]) : ℂ_[p]))⁻¹ * (matrixPadicPow p Y a - 1) - Λ‖)
        (𝓝[≠] 0) (𝓝 0)

def padicIntPowLogProps : Prop :=
  3 ≤ p → ∀ (u : ℤ_[p]) (L : ℕ), 1 ≤ L → ‖u - 1‖ = (p : ℝ) ^ (-(L : ℤ)) →
    (∀ n : ℕ, padicIntBinomialPow p u (n : ℤ_[p]) = u ^ n) ∧
    (∀ a b : ℤ_[p], padicIntBinomialPow p u (a + b) = padicIntBinomialPow p u a * padicIntBinomialPow p u b) ∧
    (∀ a : ℤ_[p], ‖padicIntBinomialPow p u a - 1‖ = ‖a‖ * ‖u - 1‖) ∧
    ∃ lg : ℤ_[p] → ℤ_[p], Continuous lg ∧
      (∀ x : ℤ_[p], ‖x - 1‖ ≤ (p : ℝ) ^ (-(L : ℤ)) → padicIntBinomialPow p u (lg x) = x) ∧
      (∀ a : ℤ_[p], lg (padicIntBinomialPow p u a) = a)

def almostEtaleDescentCp : Prop :=
  tateSenTraceCp p →
  ∀ (I : Type) [Nonempty I] (G' : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (ε c1 : ℝ),
    IsOpen (G' : Set (baseGaloisGroup p)) →
    (∀ σ ∈ G' ⊓ cyclotomicCharKer p, isNullColMatrix (V σ)) →
    (∀ σ ∈ G' ⊓ cyclotomicCharKer p, ∀ τ ∈ G' ⊓ cyclotomicCharKer p,
      V (σ * τ) = tsumMatrixMul (V σ) (fun i j => σ • V τ i j)) →
    Tendsto (fun τ => matrixSupNorm (V τ - infiniteIdentityMatrix))
      (𝓝[((G' ⊓ cyclotomicCharKer p : Subgroup (baseGaloisGroup p)) : Set (baseGaloisGroup p))] 1) (𝓝 0) →
    (∀ σ ∈ G' ⊓ cyclotomicCharKer p, matrixSupNorm (V σ - infiniteIdentityMatrix) ≤ ε) →
    0 ≤ ε → 0 < c1 → (p : ℝ) ^ c1 * ε < 1 →
    ∃ B B' : I → I → ℂ_[p], isNullColMatrix B ∧ isNullColMatrix B' ∧
      tsumMatrixMul B B' = infiniteIdentityMatrix ∧ tsumMatrixMul B' B = infiniteIdentityMatrix ∧
      matrixSupNorm (B - infiniteIdentityMatrix) ≤ (p : ℝ) ^ c1 * ε ∧
      ∀ σ ∈ G' ⊓ cyclotomicCharKer p, V σ = tsumMatrixMul B (fun i j => σ • B' i j)

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
