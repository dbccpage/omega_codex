import Mathlib

namespace PadicSections
namespace G

open scoped BigOperators

theorem map_one_of_map_mul_on_subgroup {K L : Type} [Field K] [Field L] [Algebra K L]
    (T : Subgroup (L ≃ₐ[K] L)) (c : (L ≃ₐ[K] L) → L)
    (hc0 : ∀ σ ∈ T, c σ ≠ 0) (hcm : ∀ σ ∈ T, ∀ τ ∈ T, c (σ * τ) = c σ * c τ) : c 1 = 1 := by
  have h := hcm 1 T.one_mem 1 T.one_mem
  rw [mul_one] at h
  have h0 := hc0 1 T.one_mem
  have : c 1 * c 1 = c 1 * 1 := by rw [mul_one]; exact h.symm
  exact mul_left_cancel₀ h0 this

theorem exists_ne_zero_apply_eq_mul_resolvent {K L : Type} [Field K] [Field L] [Algebra K L]
    (T : Subgroup (L ≃ₐ[K] L)) (c : (L ≃ₐ[K] L) → L)
    (hc0 : ∀ σ ∈ T, c σ ≠ 0) (hcm : ∀ σ ∈ T, ∀ τ ∈ T, c (σ * τ) = c σ * c τ)
    (hcf : ∀ σ ∈ T, ∀ τ ∈ T, σ (c τ) = c τ)
    (E : IntermediateField K L) [FiniteDimensional K E]
    (hE : ∀ σ ∈ T, (∀ x : E, σ (x : L) = x) → c σ = 1) :
    ∃ y : L, y ≠ 0 ∧ ∀ σ ∈ T, σ y = c σ * y := by
  classical
  let r : (L ≃ₐ[K] L) → (E →ₐ[K] L) := fun σ => (σ : L →ₐ[K] L).comp E.val
  have hr : ∀ σ (x : E), r σ x = σ (x : L) := fun _ _ => rfl
  have wd : ∀ σ ∈ T, ∀ τ ∈ T, r σ = r τ → c σ = c τ := by
    intro σ hσ τ hτ h
    have h1 : c (σ⁻¹ * τ) = 1 := by
      apply hE _ (T.mul_mem (T.inv_mem hσ) hτ)
      intro x
      have hx : τ (x : L) = σ (x : L) := by
        rw [← hr, ← hr, h]
      show σ⁻¹ (τ (x : L)) = x
      rw [hx]
      exact σ.symm_apply_apply x
    have h2 := hcm σ hσ (σ⁻¹ * τ) (T.mul_mem (T.inv_mem hσ) hτ)
    rw [mul_inv_cancel_left, h1, mul_one] at h2
    exact h2.symm
  let Φ : Finset (E →ₐ[K] L) := Finset.univ.filter fun φ => ∃ σ ∈ T, r σ = φ
  have memΦ : ∀ φ, φ ∈ Φ ↔ ∃ σ ∈ T, r σ = φ := by
    intro φ; simp [Φ]
  let d : (E →ₐ[K] L) → L := fun φ => if h : ∃ σ ∈ T, r σ = φ then c h.choose else 1
  have hd : ∀ τ ∈ T, d (r τ) = c τ := by
    intro τ hτ
    have h : ∃ σ ∈ T, r σ = r τ := ⟨τ, hτ, rfl⟩
    simp only [d, dif_pos h]
    exact wd _ h.choose_spec.1 _ hτ h.choose_spec.2
  let R : E → L := fun x => ∑ φ ∈ Φ, (d φ)⁻¹ * φ x
  have hequi : ∀ σ ∈ T, ∀ x, σ (R x) = c σ * R x := by
    intro σ hσ x
    simp only [R]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_nbij' (fun φ => (σ : L →ₐ[K] L).comp φ)
      (fun φ => (σ.symm : L →ₐ[K] L).comp φ) ?_ ?_ ?_ ?_ ?_
    · intro φ hφ
      obtain ⟨τ, hτ, rfl⟩ := (memΦ φ).1 hφ
      exact (memΦ _).2 ⟨σ * τ, T.mul_mem hσ hτ, AlgHom.ext fun _ => rfl⟩
    · intro φ hφ
      obtain ⟨τ, hτ, rfl⟩ := (memΦ φ).1 hφ
      exact (memΦ _).2 ⟨σ⁻¹ * τ, T.mul_mem (T.inv_mem hσ) hτ, AlgHom.ext fun _ => rfl⟩
    · intro φ _
      ext y
      simp
    · intro φ _
      ext y
      simp
    · intro φ hφ
      obtain ⟨τ, hτ, rfl⟩ := (memΦ φ).1 hφ
      have e : (σ : L →ₐ[K] L).comp (r τ) = r (σ * τ) := AlgHom.ext fun _ => rfl
      rw [e, map_mul, map_inv₀, hd τ hτ, hd _ (T.mul_mem hσ hτ), hcf σ hσ τ hτ, hcm σ hσ τ hτ,
        hr, hr, AlgEquiv.mul_apply, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hc0 σ hσ),
        one_mul]
  have hli : LinearIndependent L (fun φ : E →ₐ[K] L => (φ : E → L)) :=
    (linearIndependent_monoidHom E L).comp (fun φ : E →ₐ[K] L => (φ.toRingHom : E →* L))
      (by intro a b h; ext x; exact DFunLike.congr_fun h x)
  obtain ⟨x, hx⟩ : ∃ x, R x ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := (linearIndependent_iff'.1 hli) Φ (fun φ => (d φ)⁻¹)
      (by funext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; exact h x)
      (r 1) ((memΦ _).2 ⟨1, T.one_mem, rfl⟩)
    rw [hd 1 T.one_mem] at h1
    exact hc0 1 T.one_mem (inv_eq_zero.1 h1)
  exact ⟨R x, hx, fun σ hσ => hequi σ hσ x⟩

end G
end PadicSections
