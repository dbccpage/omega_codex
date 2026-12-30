import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part03.Statements.Part02

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions.M.T
open NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
def TameInertiaDenseFrobenius : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] [IsAlgClosure ℚ K] (l : ℕ) (w : Ideal (𝓞 K)) (ε : ℕ → K), l.Prime → l ≠ p → w.IsMaximal → (l : 𝓞 K) ∈ w → FourPuncturedLine.Z.IsCompatiblePrimitiveRootSystem₅ p ε →
  (∃ τ ∈ w.inertia (K ≃ₐ[ℚ] K), ∀ n (x : K), x ^ p ^ n = l → τ x = ε n * x) ∧ (∀ ψ : w.inertia (K ≃ₐ[ℚ] K) → AuxiliaryCoefficientType p, IsLocallyConstant ψ → (∀ g h, ψ (g * h) = ψ g + ψ h) → ∀ τ g (k : ℤ_[p]), (∀ n (x : K), x ^ p ^ n = l → τ.1 x = ε n * x ∧ g.1 x = ε n ^ k.appr n * x) → ψ g = k • ψ τ) ∧
  ∀ a, (∃ d : K ≃ₐ[ℚ] K, d • w = w ∧ cy p ℚ K d = a) ↔ ∀ n, ∃ k : ℕ, (p ^ n : ℤ_[p]) ∣ a - l ^ k
end ProPGrothendieck.GrothendieckReductions.M.T
