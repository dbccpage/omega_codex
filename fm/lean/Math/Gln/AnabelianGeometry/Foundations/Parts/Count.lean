import Mathlib

namespace PadicSections
namespace G

theorem smul_eq_smul_iff_inv_mul_smul_eq {G X : Type} [Group G] [MulAction G X] (a b : G) (z : X) :
    a • z = b • z ↔ (b⁻¹ * a) • z = z := by
  rw [mul_smul, inv_smul_eq_iff, eq_comm]

theorem smul_eq_smul_iff_of_stabilizer_key {G H X Y : Type} [Group G] [Group H] [MulAction G X]
    [MulAction H Y] (φ : G ≃* H) (x₀ : X) (y₀ : Y)
    (hSt : ∀ g : G, g • x₀ = x₀ ↔ φ g • y₀ = y₀) (a b : G) :
    a • x₀ = b • x₀ ↔ φ a • y₀ = φ b • y₀ := by
  rw [smul_eq_smul_iff_inv_mul_smul_eq, smul_eq_smul_iff_inv_mul_smul_eq (φ a), hSt, map_mul, map_inv]

theorem ncard_fixedPoints_eq_of_stabilizer_iff {G H X Y : Type} [Group G] [Group H] [MulAction G X]
    [MulAction H Y] (φ : G ≃* H) (PX : Set X) (PY : Set Y) (x₀ : X) (y₀ : Y)
    (hTX : ∀ x ∈ PX, ∃ g : G, g • x₀ = x) (hTY : ∀ y ∈ PY, ∃ h : H, h • y₀ = y)
    (hIX : ∀ g : G, g • x₀ ∈ PX) (hIY : ∀ h : H, h • y₀ ∈ PY)
    (hSt : ∀ g : G, g • x₀ = x₀ ↔ φ g • y₀ = y₀) (σ : G) :
    {x | x ∈ PX ∧ σ • x = x}.ncard = {y | y ∈ PY ∧ φ σ • y = y}.ncard := by
  have key := smul_eq_smul_iff_of_stabilizer_key φ x₀ y₀ hSt
  have hfix : ∀ g : G, σ • (g • x₀) = g • x₀ ↔ φ σ • (φ g • y₀) = φ g • y₀ := by
    intro g
    rw [← mul_smul, ← mul_smul, ← map_mul]
    exact key _ _
  refine Set.ncard_congr (fun x hx => φ (Classical.choose (hTX x hx.1)) • y₀) ?_ ?_ ?_
  · intro x hx
    have hg := Classical.choose_spec (hTX x hx.1)
    refine ⟨hIY _, ?_⟩
    have h2 := hx.2
    rw [← hg] at h2
    exact (hfix _).1 h2
  · intro a b ha hb hab
    have hga := Classical.choose_spec (hTX a ha.1)
    have hgb := Classical.choose_spec (hTX b hb.1)
    rw [← hga, ← hgb]
    exact (key _ _).2 hab
  · intro y hy
    obtain ⟨h, rfl⟩ := hTY y hy.1
    have hx : φ.symm h • x₀ ∈ {x | x ∈ PX ∧ σ • x = x} := by
      refine ⟨hIX _, (hfix _).2 ?_⟩
      rw [MulEquiv.apply_symm_apply]
      exact hy.2
    refine ⟨_, hx, ?_⟩
    have hg := Classical.choose_spec (hTX _ hx.1)
    have := (key _ _).1 hg
    rw [MulEquiv.apply_symm_apply] at this
    exact this

end G
end PadicSections
