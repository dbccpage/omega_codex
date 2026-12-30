import Mathlib

namespace PadicSections
namespace G
namespace RankTwoPrimitiveCongruence

theorem two_by_two {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Fin 2) R M) (φ : M →ₗ[R] R) (π : R) (v w : M)
    (hv : IsUnit (b.repr v 0) ∨ IsUnit (b.repr v 1))
    (hφ : IsUnit (φ (b 0)) ∨ IsUnit (φ (b 1)))
    (hφv : ∃ α, φ v = π * α) (hφw : ∃ β, φ w = π * β) :
    ∃ (r : R) (y : M), w - r • v = π • y := by
  obtain ⟨α, hα⟩ := hφv
  obtain ⟨β, hβ⟩ := hφw
  set a0 := b.repr v 0
  set a1 := b.repr v 1
  set k0 := b.repr w 0
  set k1 := b.repr w 1
  have hvs : v = a0 • b 0 + a1 • b 1 := by
    have := b.sum_repr v; rw [Fin.sum_univ_two] at this; exact this.symm
  have hws : w = k0 • b 0 + k1 • b 1 := by
    have := b.sum_repr w; rw [Fin.sum_univ_two] at this; exact this.symm
  set f0 := φ (b 0)
  set f1 := φ (b 1)
  have e1 : f0 * a0 + f1 * a1 = π * α := by
    rw [← hα, hvs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have e2 : f0 * k0 + f1 * k1 = π * β := by
    rw [← hβ, hws, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  set δ := a0 * k1 - a1 * k0
  have d1 : f1 * δ = π * (a0 * β - k0 * α) := by
    have : f1 * δ = a0 * (f0 * k0 + f1 * k1) - k0 * (f0 * a0 + f1 * a1) := by ring
    rw [this, e1, e2]; ring
  have d0 : f0 * δ = π * (k1 * α - a1 * β) := by
    have : f0 * δ = k1 * (f0 * a0 + f1 * a1) - a1 * (f0 * k0 + f1 * k1) := by ring
    rw [this, e1, e2]; ring
  obtain ⟨γ, hγ⟩ : ∃ γ, δ = π * γ := by
    rcases hφ with h | h
    · obtain ⟨u, hu⟩ := h
      refine ⟨(u⁻¹ : Rˣ) * (k1 * α - a1 * β), ?_⟩
      have : δ = (u⁻¹ : Rˣ) * (f0 * δ) := by rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [this, d0]; ring
    · obtain ⟨u, hu⟩ := h
      refine ⟨(u⁻¹ : Rˣ) * (a0 * β - k0 * α), ?_⟩
      have : δ = (u⁻¹ : Rˣ) * (f1 * δ) := by rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [this, d1]; ring
  rcases hv with h | h
  · obtain ⟨u, hu⟩ := h
    refine ⟨k0 * (u⁻¹ : Rˣ), (γ * (u⁻¹ : Rˣ)) • b 1, ?_⟩
    have hk : k1 - k0 * (u⁻¹ : Rˣ) * a1 = π * (γ * (u⁻¹ : Rˣ)) := by
      have : k1 = (u⁻¹ : Rˣ) * (a0 * k1) := by rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
      have hδ : a0 * k1 = δ + a1 * k0 := by simp only [δ]; ring
      rw [this, hδ, hγ]; ring
    have hk0 : k0 - k0 * (u⁻¹ : Rˣ) * a0 = 0 := by
      rw [← hu, mul_assoc, Units.inv_mul, mul_one, sub_self]
    rw [hws, hvs, smul_add, smul_smul, smul_smul, smul_smul]
    rw [show k0 • b 0 + k1 • b 1 - ((k0 * ↑u⁻¹ * a0) • b 0 + (k0 * ↑u⁻¹ * a1) • b 1) =
      (k0 - k0 * ↑u⁻¹ * a0) • b 0 + (k1 - k0 * ↑u⁻¹ * a1) • b 1 by
        rw [sub_smul, sub_smul]; abel]
    rw [hk0, hk, zero_smul, zero_add]
  · obtain ⟨u, hu⟩ := h
    refine ⟨k1 * (u⁻¹ : Rˣ), (-(γ * (u⁻¹ : Rˣ))) • b 0, ?_⟩
    have hk : k0 - k1 * (u⁻¹ : Rˣ) * a0 = π * (-(γ * (u⁻¹ : Rˣ))) := by
      have : k0 = (u⁻¹ : Rˣ) * (a1 * k0) := by rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
      have hδ : a1 * k0 = a0 * k1 - δ := by simp only [δ]; ring
      rw [this, hδ, hγ]
      have : k1 * (u⁻¹ : Rˣ) * a0 = (u⁻¹ : Rˣ) * (a0 * k1) := by ring
      rw [this]; ring
    have hk1 : k1 - k1 * (u⁻¹ : Rˣ) * a1 = 0 := by
      rw [← hu, mul_assoc, Units.inv_mul, mul_one, sub_self]
    rw [hws, hvs, smul_add, smul_smul, smul_smul, smul_smul]
    rw [show k0 • b 0 + k1 • b 1 - ((k1 * ↑u⁻¹ * a0) • b 0 + (k1 * ↑u⁻¹ * a1) • b 1) =
      (k0 - k1 * ↑u⁻¹ * a0) • b 0 + (k1 - k1 * ↑u⁻¹ * a1) • b 1 by
        rw [sub_smul, sub_smul]; abel]
    rw [hk1, hk, zero_smul, add_zero]

end RankTwoPrimitiveCongruence
end G
end PadicSections
