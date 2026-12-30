import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Siegel Matrix

variable {ι J : Type} [Fintype ι]

def periodVector (τ : Matrix ι ι ℂ) : (ι ⊕ ι → ℤ) →+ ι → ℂ :=
  .mk' (fun y => (fun i => (y (.inl i) : ℂ)) - τ *ᵥ fun i => (y (.inr i) : ℂ)) fun y z => by
    ext i
    simp only [Pi.add_apply, Int.cast_add, Pi.sub_apply, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring

abbrev Torus (τ : Matrix ι ι ℂ) := (ι → ℂ) ⧸ (periodVector τ).range

structure IsThetaFunction (τ : Matrix ι ι ℂ) (m : ℕ) (f : (ι → ℂ) → ℂ) : Prop where
  differentiable : Differentiable ℂ f
  automorphy : ∀ z y, letI b : ι → ℂ := fun i => (y (.inr i) : ℤ)
    f (z + periodVector τ y) = e (m * (b ⬝ᵥ z - b ⬝ᵥ τ *ᵥ b / 2)) * f z

structure IsThetaEmbedding (τ : Matrix ι ι ℂ) (m : ℕ) (f : J → (ι → ℂ) → ℂ) : Prop where
  isThetaFunction : ∀ j, IsThetaFunction τ m (f j)
  free : ∀ z, ∃ j, f j z ≠ 0
  injective : ∀ z z' (r : ℂ), (∀ j, f j z = r * f j z') → (z : Torus τ) = z'
  immersive : ∀ z v (r : ℂ), (∀ j, fderiv ℂ (f j) z v = r * f j z) → v = 0

def IsConjugation (σ : ℂ ≃+* ℂ) {τ τ' : Matrix ι ι ℂ} (Φ : Torus τ ≃+ Torus τ') : Prop :=
  ∃ (m : ℕ) (J : Type) (_ : Fintype J) (f f' : J → (ι → ℂ) → ℂ), 0 < m ∧ IsThetaEmbedding τ m f ∧
    IsThetaEmbedding τ' m f' ∧ ∀ z z' : ι → ℂ, Φ z = z' → ∃ κ : ℂ, ∀ j, σ (f j z) = κ * f' j z'

def HasTateMatrix {p : ℕ} [Fact p.Prime] {τ τ' : Matrix ι ι ℂ} (Φ : Torus τ ≃+ Torus τ')
    (u : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ_[p]) : Prop :=
  ∀ (r : ℕ) (y y' : ι ⊕ ι → ℤ), (∀ i, (p : ℤ_[p]) ^ r ∣ (u *ᵥ fun j => (y j : ℤ_[p])) i - y' i) →
    Φ (((p : ℂ) ^ r)⁻¹ • periodVector τ y : ι → ℂ) = (((p : ℂ) ^ r)⁻¹ • periodVector τ' y' : ι → ℂ)

end MainClauses.AnabelianReciprocity.Forms.Prym
