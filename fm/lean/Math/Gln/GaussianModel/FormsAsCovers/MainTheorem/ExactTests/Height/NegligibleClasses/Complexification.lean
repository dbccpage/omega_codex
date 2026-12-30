import Mathlib

noncomputable section
namespace FormsAsCovers.Summit.Height
open TensorProduct
open Complex (I)
variable {N N' M : Type} [CommRing N] [Algebra ℝ N] [CommRing N'] [Algebra ℝ N'] (K : Ideal N) {K' : Ideal N'}

def ComplexifiedQuotient : Type := ℂ ⊗[ℝ] (N ⧸ K)

theorem tmul_eq_zero [AddCommGroup M] [Module ℝ M] {a b : M} : (1 : ℂ) ⊗ₜ[ℝ] a + I ⊗ₜ b = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h => ⟨by simpa using congr(TensorProduct.lid ℝ M (Complex.reLm.rTensor M $h)), by simpa using congr(TensorProduct.lid ℝ M (Complex.imLm.rTensor M $h))⟩, by simp +contextual⟩

theorem mul_parts [CommRing M] [Algebra ℂ M] (a b c d : M) : (a + I • b) * (c + I • d) = a * c - b * d + I • (a * d + b * c) := by
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, Complex.I_mul_I]; module

theorem algebraMap_parts [CommRing M] [Algebra ℂ M] (c : ℂ) : algebraMap ℂ M c = algebraMap ℂ M c.re + I • algebraMap ℂ M c.im := by
  rw [Algebra.smul_def, ← map_mul, ← map_add, mul_comm, Complex.re_add_im]

namespace ComplexifiedQuotient
instance instCommRing : CommRing (ComplexifiedQuotient K) := inferInstanceAs (CommRing (ℂ ⊗[ℝ] (N ⧸ K)))
instance instAlgebraComplex : Algebra ℂ (ComplexifiedQuotient K) := inferInstanceAs (Algebra ℂ (ℂ ⊗[ℝ] (N ⧸ K)))

def equiv : ℂ ⊗[ℝ] (N ⧸ K) ≃ₐ[ℂ] ComplexifiedQuotient K := .refl

def of : N →ₐ[ℝ] ComplexifiedQuotient K := ((equiv K).toAlgHom.restrictScalars ℝ).comp (Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ ℝ K))

variable {K}
theorem smul_of (c : ℂ) (a) : c • of K a = equiv K (c ⊗ₜ Ideal.Quotient.mk K a) := by rw [tmul_eq_smul_one_tmul, map_smul]; rfl

theorem exists_eq (x : ComplexifiedQuotient K) : ∃ a b, x = of K a + I • of K b := by
  obtain ⟨x, rfl⟩ := (equiv K).surjective x
  induction x with
  | tmul c a =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨c.re • a, c.im • a, by rw [← smul_of, map_smul, map_smul, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, mul_comm, Complex.re_add_im]⟩
  | add _ _ h k => obtain ⟨⟨a, b, h⟩, c, d, k⟩ := And.intro h k; exact ⟨a + c, b + d, by simp only [map_add, h, k]; module⟩

theorem eq_zero_iff {a b} : of K a + I • of K b = 0 ↔ a ∈ K ∧ b ∈ K := by
  rw [← one_smul ℂ (of K a), smul_of, smul_of, ← map_add, EmbeddingLike.map_eq_zero_iff, tmul_eq_zero]; simp only [Ideal.Quotient.eq_zero_iff_mem]

theorem of_eq_zero {a} : of K a = 0 ↔ a ∈ K := by simpa using eq_zero_iff (K := K) (a := a) (b := 0)

theorem of_eq_of {a b} : of K a = of K b ↔ a - b ∈ K := by rw [← sub_eq_zero, ← map_sub, of_eq_zero]

section
variable [AddCommGroup M] [Module ℂ M] (f : N →ₗ[ℝ] M) (h : ∀ x ∈ K, f x = 0)
def lift : ComplexifiedQuotient K →ₗ[ℂ] M := (((K.restrictScalars ℝ).liftQ f h : N ⧸ K →ₗ[ℝ] M).liftBaseChange ℂ) ∘ₗ (equiv K).symm.toLinearMap
@[simp] theorem lift_of (a) : lift f h (of K a) = f a := one_smul ℂ (f a)
end

variable (f : N →ₐ[ℝ] N') (h : ∀ x ∈ K, f x ∈ K')
def map : ComplexifiedQuotient K →ₐ[ℂ] ComplexifiedQuotient K' := ((equiv K').toAlgHom.comp (Algebra.TensorProduct.map (.id ℂ ℂ) (Ideal.quotientMapₐ K' f h))).comp (equiv K).symm.toAlgHom
@[simp] theorem map_of (a) : map f h (of K a) = of K' (f a) := rfl

def conj : ComplexifiedQuotient K →+* ComplexifiedQuotient K := (Algebra.TensorProduct.map Complex.conjAe.toAlgHom (.id ℝ (N ⧸ K))).toRingHom

theorem conj_eq (a b) : conj (of K a + I • of K b) = of K a + I • of K (-b) := by
  have k (c : ℂ) a : conj (c • of K a) = (starRingEnd ℂ) c • of K a := by rw [smul_of, smul_of]; rfl
  rw [← one_smul ℂ (of K a), map_add, k, k]; simp

instance : StarRing (ComplexifiedQuotient K) where
  star := conj
  star_involutive x := by obtain ⟨a, b, rfl⟩ := exists_eq x; rw [conj_eq, conj_eq, neg_neg]
  star_mul _ _ := (map_mul ..).trans (mul_comm ..)
  star_add := map_add _

theorem star_eq (a b) : star (of K a + I • of K b) = of K a + I • of K (-b) := conj_eq a b

theorem mul_star (a b) : (of K a + I • of K b) * star (of K a + I • of K b) = of K (a ^ 2 + b ^ 2) := by rw [star_eq, mul_parts]; simp [sq, mul_comm]

attribute [irreducible] of lift map conj
end ComplexifiedQuotient
end FormsAsCovers.Summit.Height
