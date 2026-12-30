import Gln.GaussianModel.AllRanks.Theta.Translations
import Gln.GaussianModel.AllRanks.TestFunctions.Operations
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter 𝔸
variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [World L] {n : ℕ} {P : Type} [MulAction (Shift (Fin n → 𝔸)) P]
  [Points (Shift (Fin n → 𝔸)) P] {C : Curve Ω (Shift (Fin n → 𝔸)) P} {v : C.Var}

structure General.HasThetas (H : General v L) (ρ : Test (Fin n) ℝ → InvertibleMatrixClass L) : Prop where
  shifts : H.HasShifts
  absorbs {N : ℕ} : N ≠ 0 → ∃ (c : ℝ) (k : ℕ), ∀ u : Fin n → 𝔸, finite u ∈ lattice (Fin n) (N : ℚ)⁻¹ →
    H.Absorbs (shift u • ·) (c * (1 + ‖real u‖) ^ k)
  theta {σ : Test (Fin n) ℝ} : HasCompactSupport σ → ∫ x, σ x = 0 → ∃ s, ∀ t > 0, ∃ Θ,
    H.IsTheta (fun g => t * σ (shift.symm g)) (fun g => ρ (t • Test.translate (-shift.symm g) σ)) (t * s) Θ

end Grand
