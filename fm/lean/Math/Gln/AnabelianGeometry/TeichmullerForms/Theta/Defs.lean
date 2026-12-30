import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open Siegel

variable {p : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d]

structure IsWeilUnit (δ : ℚ_[p]) : Prop where
  norm_lt_one : ‖δ‖ < 1
  quadratic : ∃ t ∈ awayInt p, |t| < 2 ∧ δ ^ 2 - (t : ℚ) * δ + 1 = 0

structure IsHalf (δ : ℚ_[p]) (ι : (d → ℚ_[p]) →ₗ[ℚ_[p]] d ⊕ d → ℚ_[p]) : Prop where
  norm_eq : ∀ y, ‖ι y‖ = ‖y‖
  pairing_eq : ∀ y z, pairing (ι y) (ι z) = 0
  even : ∀ y, ‖y‖ ≤ 1 → ‖splitForm (ι y) / 2‖ ≤ 1
  independent : LinearIndependent ℚ fun i => LinearMap.proj i ∘ₗ ι
  smul_mem : ∀ ξ ∈ Nil.coordSpan ι, δ • ξ ∈ Nil.coordSpan ι

def IsHalfTheta (δ : ℚ_[p]) (ϑ : (d → ℚ_[p]) → ℂ) : Prop :=
  ∃ τ ∈ upperHalfSpace d, ∃ (ι : _) (κ : ℂ), IsHalf δ ι ∧ ∀ y, ϑ y = κ * theta τ (ι y)

structure IsHomogeneous {R : Type*} [AddCommMonoid R] (δ : ℚ_[p]) (c : ℕ) (Θ : (d → ℚ_[p]) → R) : Prop where
  pos : 0 < c
  periodic : ∀ a, ‖a‖ ≤ 1 → Function.Periodic Θ a
  sum_eq : ∀ y, ∑ a : d → Fin (p ^ δ.valuation.toNat), Θ (y + fun i => (a i : ℕ) / δ) = c • Θ (δ • y)

def tensorPower {V R : Type*} [CommMonoid R] (n : ℕ) (ϑ : V → R) (y : Fin n → V) : R := ∏ i, ϑ (y i)

end MainClauses.AnabelianReciprocity.Forms.Theta
