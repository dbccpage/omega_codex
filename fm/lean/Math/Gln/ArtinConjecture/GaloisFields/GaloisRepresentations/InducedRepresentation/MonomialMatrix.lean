import Mathlib
set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.InducedMonomialMatrix
open scoped Classical

variable {G : Type} [Group G]

def mono {R : Type} [Zero R] {N : ℕ} (Hm : Subgroup G) (s : Fin N → G) (χ : G → R) (g : G) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun x y => if (s x)⁻¹ * g * s y ∈ Hm then χ ((s x)⁻¹ * g * s y) else 0

structure Setup {R : Type} [CommRing R] {N : ℕ} (Hk Hm H D : Subgroup G) (s : Fin N → G) (χ : G → R) : Prop where
  sk : ∀ x, s x ∈ Hk
  sectionInjective : ∀ x y, (s x)⁻¹ * s y ∈ Hm → x = y
  exists_coset_representative : ∀ g ∈ Hk, ∃ x, (s x)⁻¹ * g ∈ Hm
  mul : ∀ a ∈ Hm, ∀ b ∈ Hm, χ (a * b) = χ a * χ b
  ne : ∀ a ∈ Hm, χ a ≠ 0
  HH : H ≤ Hk
  SmallSubgroupLe : D ≤ H
  Dc : ∀ h ∈ D, ∀ x, (s x)⁻¹ * h * s x ∈ Hm
  dist : ∀ x y, x ≠ y → ∃ h ∈ D, χ ((s x)⁻¹ * h * s x) ≠ χ ((s y)⁻¹ * h * s y)
  tr : ∀ x y, ∃ g ∈ H, (s x)⁻¹ * g * s y ∈ Hm

theorem mono_mul {R : Type} [CommRing R] {N : ℕ} {Hk Hm : Subgroup G} {s : Fin N → G} {χ : G → R}
    (sk : ∀ x, s x ∈ Hk) (sinj : ∀ x y, (s x)⁻¹ * s y ∈ Hm → x = y) (exists_coset_representative : ∀ g ∈ Hk, ∃ x, (s x)⁻¹ * g ∈ Hm)
    (hmul : ∀ a ∈ Hm, ∀ b ∈ Hm, χ (a * b) = χ a * χ b) {g₁ g₂ : G} (h₂ : g₂ ∈ Hk) :
    mono Hm s χ (g₁ * g₂) = mono Hm s χ g₁ * mono Hm s χ g₂ := by
  ext x z
  obtain ⟨y0, hy0⟩ := exists_coset_representative (g₂ * s z) (mul_mem h₂ (sk z))
  have hy0' : (s y0)⁻¹ * g₂ * s z ∈ Hm := by rwa [mul_assoc]
  have jumpPattern_of_ne : ∀ y, y ≠ y0 → (s y)⁻¹ * g₂ * s z ∉ Hm := by
    intro y hy hm
    apply hy
    apply sinj
    have := mul_mem hm (inv_mem hy0')
    simpa [mul_assoc] using this
  rw [Matrix.mul_apply, Finset.sum_eq_single y0]
  · simp only [mono, Matrix.of_apply]
    have e : (s x)⁻¹ * (g₁ * g₂) * s z = ((s x)⁻¹ * g₁ * s y0) * ((s y0)⁻¹ * g₂ * s z) := by group
    rw [e, if_pos hy0']
    by_cases h1 : (s x)⁻¹ * g₁ * s y0 ∈ Hm
    · rw [if_pos (mul_mem h1 hy0'), if_pos h1, hmul _ h1 _ hy0']
    · rw [if_neg h1, zero_mul, if_neg]
      intro hc
      have e2 : (s x)⁻¹ * g₁ * s y0 * ((s y0)⁻¹ * g₂ * s z) * ((s y0)⁻¹ * g₂ * s z)⁻¹ = (s x)⁻¹ * g₁ * s y0 := by
        group
      exact h1 (e2 ▸ mul_mem hc (inv_mem hy0'))
  · intro y _ hy
    simp only [mono, Matrix.of_apply, if_neg (jumpPattern_of_ne y hy), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem chi_one {R : Type} [CommRing R] [IsDomain R] {Hm : Subgroup G} {χ : G → R}
    (hmul : ∀ a ∈ Hm, ∀ b ∈ Hm, χ (a * b) = χ a * χ b) (hne : ∀ a ∈ Hm, χ a ≠ 0) : χ 1 = 1 := by
  have h := hmul 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h
  have h2 : χ 1 * (χ 1 - 1) = 0 := by rw [mul_sub, ← h, mul_one, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (hne 1 (one_mem _))
  · exact sub_eq_zero.mp h3

theorem mono_one {R : Type} [CommRing R] [IsDomain R] {N : ℕ} {Hm : Subgroup G} {s : Fin N → G} {χ : G → R}
    (sinj : ∀ x y, (s x)⁻¹ * s y ∈ Hm → x = y)
    (hmul : ∀ a ∈ Hm, ∀ b ∈ Hm, χ (a * b) = χ a * χ b) (hne : ∀ a ∈ Hm, χ a ≠ 0) :
    mono Hm s χ 1 = 1 := by
  ext x y
  simp only [mono, Matrix.of_apply, mul_one]
  by_cases hxy : x = y
  · subst hxy; simp [chi_one hmul hne]
  · rw [if_neg (fun h => hxy (sinj x y h)), Matrix.one_apply_ne hxy]

theorem mono_diag {R : Type} [CommRing R] {N : ℕ} {Hm : Subgroup G} {s : Fin N → G} {χ : G → R}
    (sinj : ∀ x y, (s x)⁻¹ * s y ∈ Hm → x = y) {h : G} (hD : ∀ x, (s x)⁻¹ * h * s x ∈ Hm) :
    mono Hm s χ h = Matrix.diagonal fun y => χ ((s y)⁻¹ * h * s y) := by
  ext x y
  simp only [mono, Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy; simp [hD x]
  · rw [Matrix.diagonal_apply_ne _ hxy, if_neg]
    intro hm
    apply hxy
    apply sinj
    simpa [mul_assoc] using mul_mem hm (inv_mem (hD y))

end ArtinGaloisProofs.InducedMonomialMatrix
