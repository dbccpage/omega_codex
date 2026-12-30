import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Matrix

theorem character_average_mul_self {E G : Type} [Field E] [Group G] [Fintype G] {r : ℕ}
    (T : G →* Matrix (Fin r) (Fin r) E) (θ : G → E) (hθ : ∀ h k, θ (h * k) = θ h * θ k)
    (hn : (Fintype.card G : E) ≠ 0) :
    ((Fintype.card G : E)⁻¹ • ∑ h, θ h • T h) * ((Fintype.card G : E)⁻¹ • ∑ h, θ h • T h) =
      (Fintype.card G : E)⁻¹ • ∑ h, θ h • T h := by
  have key : (∑ h, θ h • T h) * (∑ h, θ h • T h) = (Fintype.card G : E) • ∑ h, θ h • T h := by
    rw [Finset.sum_mul_sum]
    have : ∀ h : G, ∑ k, θ h • T h * θ k • T k = ∑ g, θ g • T g := by
      intro h
      exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun k => by
        rw [Equiv.coe_mulLeft, smul_mul_smul_comm, hθ, map_mul])
    simp only [this, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul E]
  rw [smul_mul_smul_comm, key, smul_smul]
  congr 1
  field_simp

theorem mul_comm_smul_sum_character_smul {E G : Type} [Field E] [Group G] [Fintype G] {r : ℕ}
    (T : G →* Matrix (Fin r) (Fin r) E) (θ : G → E) (N : Matrix (Fin r) (Fin r) E)
    (hN : ∀ h, N * T h = T h * N) (c : E) :
    N * (c • ∑ h, θ h • T h) = (c • ∑ h, θ h • T h) * N := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hN]

theorem trace_mul_smul_sum_character_smul {E G : Type} [Field E] [Group G] [Fintype G] {r : ℕ}
    (T : G →* Matrix (Fin r) (Fin r) E) (θ : G → E) (N : Matrix (Fin r) (Fin r) E) (c : E) :
    Matrix.trace (N * (c • ∑ h, θ h • T h)) = c * ∑ h, θ h * Matrix.trace (N * T h) := by
  rw [Matrix.mul_smul, Matrix.trace_smul, Finset.mul_sum, Matrix.trace_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end G
end PadicSections
