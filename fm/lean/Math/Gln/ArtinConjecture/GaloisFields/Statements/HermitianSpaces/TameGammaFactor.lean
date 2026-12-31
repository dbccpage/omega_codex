import Mathlib

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TameGammaFactor
open IsLocalRing Classical

abbrev PadicGroupRing (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] : Type := MonoidAlgebra (PadicComplexInt p) Γ

def ev {p : ℕ} [Fact p.Prime] {Γ : Type} [CommGroup Γ] (χ : Γ →* ℂ_[p]ˣ) (x : PadicGroupRing p Γ) : ℂ_[p] :=
  MonoidAlgebra.lift (PadicComplexInt p) ℂ_[p] Γ ((Units.coeHom ℂ_[p]).comp χ) x

def gamTame {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fintype R] [DecidableEq R] (q f : ℕ)
    (ψ : AddChar R ℂ_[p]) (ηu : Rˣ → ℂ_[p]) (a : ℂ_[p]) : ℂ_[p] :=
  if ∀ u, ηu u = 1 then (1 - a) / (1 - a⁻¹ / q) else a ^ f * ∑ u : Rˣ, (ηu u)⁻¹ * ψ u

def GammaFactorInterpolation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [CommGroup Γ] [Fintype Γ], IsPGroup p Γ →
  ∀ (R : Type) [CommRing R] [Fintype R] [DecidableEq R] [IsLocalRing R] (q f : ℕ),
    Nat.card (ResidueField R) = q → ¬ p ∣ q → 1 ≤ f → (maximalIdeal R).IsPrincipal →
    maximalIdeal R ^ f = ⊥ → maximalIdeal R ^ (f - 1) ≠ ⊥ →
  ∀ (ψ : AddChar R ℂ_[p]), (∃ x ∈ maximalIdeal R ^ (f - 1), ψ x ≠ 1) →
  ∀ (ϕu : Rˣ →* ℂ_[p]ˣ) (a₀ : ℂ_[p]ˣ), ‖(a₀ : ℂ_[p])‖ = 1 → (∀ u, ‖(ϕu u : ℂ_[p])‖ = 1) →
    (f = 1 ∨ ∃ u : Rˣ, (u : R) - 1 ∈ maximalIdeal R ^ (f - 1) ∧ ϕu u ≠ 1) →
  ∀ (r : Rˣ →* Γ), (∀ u : Rˣ, (u : R) - 1 ∈ maximalIdeal R → r u = 1) → ∀ gϖ : Γ,
    ∃ ε₀ : PadicGroupRing p Γ, IsUnit ε₀ ∧ ∀ χ : Γ →* ℂ_[p]ˣ,
      let ηu : Rˣ → ℂ_[p] := fun u => (ϕu u : ℂ_[p]) * (χ (r u) : ℂ_[p])
      let x : ℂ_[p] := (a₀ : ℂ_[p]) * (χ gϖ : ℂ_[p])
      let nv : ℂ_[p] := if f = 1 then ∑ u : Rˣ, ηu u else 0
      ((∀ u, ηu u = 1) → x * q ≠ 1) →
        gamTame q f ψ ηu x * (1 - (1 + nv) * x) = ev χ ε₀ * (1 + nv) * (1 - x)

end ArtinGalois.TameGammaFactor
