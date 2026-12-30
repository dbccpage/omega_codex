import Mathlib

noncomputable section
namespace FormsAsCovers.Summit.Height
open TensorProduct
variable (C A : Type) [CommRing C] [Algebra ℂ C] [CommRing A] [Algebra ℂ A]

structure GreenClassMap where
  a : C →ₗ[ℂ] A
  one (f) : a 1 * a f = 0
  third (k f g h) : a k * a (f * g * h) + a (k * f * g) * a h + a (k * g * h) * a f + a (k * f * h) * a g = a (k * f) * a (g * h) + a (k * g) * a (f * h) + a (k * h) * a (f * g)
  square (k f) : a k * a (f ^ 2) ^ 2 + 4 * a (k * f ^ 2) * a f ^ 2 = 4 * a (k * f) * a f * a (f ^ 2)

namespace GreenClassMap
variable {C A} (G : GreenClassMap C A)

def eval : A ⊗[ℂ] C →ₗ[A] A := G.a.liftBaseChange A

def null : Ideal (A ⊗[ℂ] C) where
  carrier := {ω | ∀ k, G.eval (k * ω) = 0}
  zero_mem' := by simp
  add_mem' x y k := by simp only [mul_add, map_add, x k, y k, add_zero]
  smul_mem' c _ x k := by simpa only [smul_eq_mul, mul_assoc] using x (k * c)

def bracket (f g : C) : A ⊗[ℂ] C := G.a (f * g) ⊗ₜ 1 - G.a f ⊗ₜ g - G.a g ⊗ₜ f

def flat (r : C) (c : A) : A ⊗[ℂ] C := G.a r ⊗ₜ r - (2⁻¹ : ℂ) • G.bracket r r + c ⊗ₜ (r ^ 2)

def cross (f g f' g' : C) : A ⊗[ℂ] C :=
  1 ⊗ₜ (g * g') * G.bracket f f' - 1 ⊗ₜ (g * f') * G.bracket f g' - 1 ⊗ₜ (f * g') * G.bracket g f' + 1 ⊗ₜ (f * f') * G.bracket g g'

variable {ι κ : Type} [Fintype ι]

structure IsRay (M : Matrix ι ι C) (c : A) : Prop where
  rank (i j k l) : M i j * M k l = M i l * M k j
  flat (s t : ι → ℂ) : G.flat (∑ i, ∑ j, (s i * t j) • M i j) c ∈ G.null

def Agree (M : Matrix ι ι C) (N : Matrix κ κ C) : Prop :=
  ∀ i j k i' j' k', G.cross (M i j) (M i k) (N j' i') (N k' i') ∈ G.null ∧ G.cross (M j i) (M k i) (N i' j') (N i' k') ∈ G.null

variable [StarRing C]

structure Stalk where
  K : Ideal C
  J : Ideal (A ⊗[ℂ] C)
  null : G.null ≤ J
  zero {f} : f ∈ K → 1 ⊗ₜ f ∈ J ∧ G.a f ⊗ₜ 1 ∈ J
  real {ι : Type} [Fintype ι] {f : ι → C} : ∑ i, f i * star (f i) ∈ K → ∀ i, f i ∈ K

def Decides (s : Set C) : Prop := ∀ ω, (∀ σ : G.Stalk, (∀ f ∈ s, f ∈ σ.K ∨ IsUnit (Ideal.Quotient.mk σ.K f)) → ω ∈ σ.J) → ω ∈ G.null

end GreenClassMap
end FormsAsCovers.Summit.Height
