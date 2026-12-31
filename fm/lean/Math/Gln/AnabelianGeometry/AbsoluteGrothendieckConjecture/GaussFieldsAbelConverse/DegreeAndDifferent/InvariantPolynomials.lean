import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DegreeAndDifferent.SimpleExtensions

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

open Polynomial Classical

variable {CC : Type} [Field CC]

def nodalProductPoly (R : Finset CC) (y : CC → CC) : Polynomial CC := ∏ γ ∈ R, (X - C (y γ))

def weightedNodalSumPoly (R : Finset CC) (y w : CC → CC) : Polynomial CC :=
  ∑ β ∈ R, C (w β) * ∏ γ ∈ R.erase β, (X - C (y γ))

theorem image_ringEquiv_eq_of_mem (R : Finset CC) (τ : CC ≃+* CC) (hR : ∀ β ∈ R, τ β ∈ R) : R.image τ = R :=
  Finset.eq_of_subset_of_card_le (fun b hb => by
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hb
      exact hR β hβ)
    (by rw [Finset.card_image_of_injective _ τ.injective])

theorem prod_comp_ringEquiv_of_mem (R : Finset CC) (τ : CC ≃+* CC) (hR : ∀ β ∈ R, τ β ∈ R)
    (g : CC → Polynomial CC) : ∏ γ ∈ R, g (τ γ) = ∏ γ ∈ R, g γ := by
  have h := Finset.prod_image (s := R) (g := τ) (f := g) (fun a _ b _ h => τ.injective h)
  rw [image_ringEquiv_eq_of_mem R τ hR] at h
  exact h.symm

theorem nodalProductPoly_map (R : Finset CC) (y : CC → CC) (τ : CC ≃+* CC) (hR : ∀ β ∈ R, τ β ∈ R)
    (hy : ∀ β ∈ R, τ (y β) = y (τ β)) : (nodalProductPoly R y).map (τ : CC →+* CC) = nodalProductPoly R y := by
  rw [nodalProductPoly, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  rw [Finset.prod_congr rfl (fun γ hγ => by
    rw [show (τ : CC →+* CC) (y γ) = y (τ γ) from hy γ hγ])]
  exact prod_comp_ringEquiv_of_mem R τ hR (fun γ => X - C (y γ))

theorem weightedNodalSumPoly_map (R : Finset CC) (y w : CC → CC) (τ : CC ≃+* CC)
    (hR : ∀ β ∈ R, τ β ∈ R) (hy : ∀ β ∈ R, τ (y β) = y (τ β))
    (hw : ∀ β ∈ R, τ (w β) = w (τ β)) : (weightedNodalSumPoly R y w).map (τ : CC →+* CC) = weightedNodalSumPoly R y w := by
  rw [weightedNodalSumPoly, Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  have hin : ∀ β ∈ R, ∏ γ ∈ R.erase β, (X - C ((τ : CC →+* CC) (y γ))) =
      ∏ γ ∈ R.erase (τ β), (X - C (y γ)) := by
    intro β hβ
    rw [Finset.prod_congr rfl (fun γ hγ => by
      rw [show (τ : CC →+* CC) (y γ) = y (τ γ) from hy γ (Finset.mem_of_mem_erase hγ)])]
    have h := Finset.prod_image (s := R.erase β) (g := τ) (f := fun γ => X - C (y γ))
      (fun a _ b _ h => τ.injective h)
    rw [Finset.image_erase τ.injective, image_ringEquiv_eq_of_mem R τ hR] at h
    exact h.symm
  rw [Finset.sum_congr rfl (fun β hβ => by
    rw [hin β hβ, show (τ : CC →+* CC) (w β) = w (τ β) from hw β hβ])]
  have h := Finset.sum_image (s := R) (g := τ)
    (f := fun β => C (w β) * ∏ γ ∈ R.erase β, (X - C (y γ))) (fun a _ b _ h => τ.injective h)
  rw [image_ringEquiv_eq_of_mem R τ hR] at h
  exact h.symm

theorem coeff_of_map (q : Polynomial CC) (τ : CC ≃+* CC) (h : q.map (τ : CC →+* CC) = q)
    (n : ℕ) : τ (q.coeff n) = q.coeff n := by
  have := congrArg (fun r => r.coeff n) h
  simp only [coeff_map] at this
  exact this

theorem eval_nodalProductPoly (R : Finset CC) (y : CC → CC) (x0 : CC) (hx0 : x0 ∈ R) :
    (nodalProductPoly R y).eval (y x0) = 0 := by
  rw [nodalProductPoly, eval_prod]
  exact Finset.prod_eq_zero hx0 (by simp)

theorem W_eval (R : Finset CC) (y w : CC → CC) (x0 : CC) (hx0 : x0 ∈ R) :
    (weightedNodalSumPoly R y w).eval (y x0) = w x0 * ∏ γ ∈ R.erase x0, (y x0 - y γ) := by
  rw [weightedNodalSumPoly, eval_finsetSum, Finset.sum_eq_single x0]
  · simp [eval_prod]
  · intro β hβ hne
    rw [eval_mul, eval_prod]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hne, hx0⟩) ?_)
    simp
  · intro h; exact absurd hx0 h

theorem derivative_nodalProductPoly (R : Finset CC) (y : CC → CC) :
    derivative (nodalProductPoly R y) = weightedNodalSumPoly R y (fun _ => 1) := by
  rw [nodalProductPoly, derivative_prod_finset, weightedNodalSumPoly]
  simp

end AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

end
