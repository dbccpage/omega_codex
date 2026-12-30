import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.ValuationComapFiberCard

variable {F N : Type} [Field F] [Field N] [Algebra F N]

theorem comap_mul (U : ValuationSubring N) (g h : N ≃ₐ[F] N) :
    U.comap ((g * h : N ≃ₐ[F] N) : N ≃+* N).toRingHom =
      (U.comap (g : N ≃+* N).toRingHom).comap (h : N ≃+* N).toRingHom := by
  ext x; simp [AlgEquiv.mul_apply]

theorem comap_one (U : ValuationSubring N) :
    U.comap ((1 : N ≃ₐ[F] N) : N ≃+* N).toRingHom = U := by
  ext x; simp

theorem card_fiber (U₀ : ValuationSubring N) (g₁ : N ≃ₐ[F] N) :
    Nat.card {g : N ≃ₐ[F] N // U₀.comap (g : N ≃+* N).toRingHom = U₀.comap (g₁ : N ≃+* N).toRingHom} =
      Nat.card {g : N ≃ₐ[F] N // U₀.comap (g : N ≃+* N).toRingHom = U₀} := by
  apply Nat.card_congr
  refine
    { toFun := fun g => ⟨g.1 * g₁⁻¹, ?_⟩
      invFun := fun g => ⟨g.1 * g₁, ?_⟩
      left_inv := fun g => by ext1; simp
      right_inv := fun g => by ext1; simp }
  · rw [comap_mul, g.2, ← comap_mul, mul_inv_cancel, comap_one]
  · rw [comap_mul, g.2]

end PadicSections.G.ValuationComapFiberCard
