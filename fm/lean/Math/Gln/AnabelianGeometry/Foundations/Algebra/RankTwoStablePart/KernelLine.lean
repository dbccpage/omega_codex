import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

variable {R F M M1 Q : Type} [CommRing R] [CommRing F] [AddCommGroup M] [Module R M]
  [AddCommGroup M1] [Module F M1] [AddCommGroup Q] [Module R Q]

theorem exists_mem_ker_smul_eq_of_map_smul_eq_zero (P : R) (κ : ℕ) (hκ : 1 ≤ κ) (hPk : P ^ κ = 0) (θ : M →ₗ[R] Q) (σ : Q →ₗ[R] M)
    (hσ : ∀ m, θ (σ (θ m)) = θ m) (hQ : ∀ q : Q, P • q = 0 → ∃ q', q = P ^ (κ - 1) • q')
    (m : M) (hm : θ (P • m) = 0) : ∃ a, θ a = 0 ∧ P • m = P • a := by
  refine ⟨m - σ (θ m), by rw [map_sub, hσ, sub_self], ?_⟩
  rw [map_smul] at hm
  obtain ⟨q', hq'⟩ := hQ _ hm
  have : P • σ (θ m) = 0 := by
    rw [hq', map_smul, smul_smul, ← pow_succ', Nat.sub_add_cancel hκ, hPk, zero_smul]
  rw [smul_sub, this, sub_zero]

theorem ker_eq_line_of_reduction_line (P : R) (κ : ℕ) (hκ : 1 ≤ κ) (hPk : P ^ κ = 0) (θ : M →ₗ[R] Q) (σ : Q →ₗ[R] M)
    (hσ : ∀ m, θ (σ (θ m)) = θ m) (hQ : ∀ q : Q, P • q = 0 → ∃ q', q = P ^ (κ - 1) • q')
    (red : R →+* F) (hred : Function.Surjective red)
    (π : M →+ M1) (hπs : ∀ (r : R) (x : M), π (r • x) = red r • π x)
    (hπk : ∀ x, π x = 0 → ∃ y, x = P • y)
    (x : M) (hx : θ x = 0) (hl : ∀ y, θ y = 0 → ∃ f : F, π y = f • π x) :
    ∀ y, θ y = 0 → ∃ r : R, y = r • x := by
  have key : ∀ k : ℕ, ∀ y, θ y = 0 → ∃ r : R, ∃ z, θ z = 0 ∧ y = r • x + P ^ k • z := by
    intro k
    induction k with
    | zero => intro y hy; exact ⟨0, y, hy, by simp⟩
    | succ k ih =>
      intro y hy
      obtain ⟨r, z, hz, rfl⟩ := ih y hy
      obtain ⟨f, hf⟩ := hl z hz
      obtain ⟨r', rfl⟩ := hred f
      have h0 : π (z - r' • x) = 0 := by
        rw [map_sub, hπs, hf, sub_self]
      obtain ⟨m, hm⟩ := hπk _ h0
      have hθ : θ (P • m) = 0 := by rw [← hm, map_sub, hz, map_smul, hx, smul_zero, sub_zero]
      obtain ⟨a, ha, hPa⟩ := exists_mem_ker_smul_eq_of_map_smul_eq_zero P κ hκ hPk θ σ hσ hQ m hθ
      refine ⟨r + P ^ k * r', a, ha, ?_⟩
      have : z = r' • x + P • a := by rw [← hPa, ← hm]; abel
      rw [this, smul_add, smul_smul, smul_smul, ← pow_succ, add_smul, mul_comm (P ^ k) r']
      abel
  intro y hy
  obtain ⟨r, z, _, h⟩ := key κ y hy
  exact ⟨r, by rw [h, hPk, zero_smul, add_zero]⟩

end Hzk
end G
end PadicSections
