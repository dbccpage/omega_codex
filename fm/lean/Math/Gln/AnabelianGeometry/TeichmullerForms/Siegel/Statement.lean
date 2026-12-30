import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology

variable (p : ℕ) [Fact p.Prime] (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def Transformation : Prop :=
  ∀ γ : Matrix (n ⊕ n) (n ⊕ n) ℤ, IsSimilitude 1 γ → ∀ τ ∈ upperHalfSpace n,
    moebius γ τ ∈ upperHalfSpace n ∧ ∃ κ : ℂ, κ ≠ 0 ∧ ‖κ‖ ^ 2 = ‖(denom γ τ).det‖ ∧
      (∀ y, realTheta (moebius γ τ) (γ.map (↑) *ᵥ y) = κ * realTheta τ y) ∧
      ∀ y : n ⊕ n → ℚ_[p], theta (moebius γ τ) (γ.map (↑) *ᵥ y) = κ * theta τ y

def Uniqueness : Prop :=
  ∀ τ ∈ upperHalfSpace n, ∀ τ' ∈ upperHalfSpace n, ∀ (w : Matrix (n ⊕ n) (n ⊕ n) ℚ_[p]) (κ : ℂ),
    w.det ≠ 0 → (∀ y, theta τ' (w *ᵥ y) = κ * theta τ y) →
      ∃ γ : Matrix (n ⊕ n) (n ⊕ n) ℤ, IsSimilitude 1 γ ∧ w = γ.map (↑) ∧ τ' = moebius γ τ

def Immersion : Prop :=
  ∀ τ ∈ upperHalfSpace n, ∀ (Δ : Matrix n n ℂ) (s : ℂ), Δ.IsSymm →
    (∀ y : n ⊕ n → ℚ_[p], deriv (fun t : ℂ => theta (τ + t • Δ) y) 0 = s * theta τ y) → Δ = 0

def Continuity : Prop :=
  ∀ (ψ : ℚ_[p] → ℂ) (ϑ : (n ⊕ n → ℚ_[p]) → ℂ) τ u, ϑ ≠ 0 → HasPeriod ψ ϑ τ u → ∀ U ∈ 𝓝 (τ, u),
    ∀ᶠ ϑ' in 𝓝 ϑ, IsThetaNull ψ ϑ' → ∃ x ∈ U, HasPeriod ψ ϑ' x.1 x.2

def Conjugation : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (ψ : ℚ_[p] → ℂ) (ϑ : (n ⊕ n → ℚ_[p]) → ℂ),
    IsThetaNull ψ ϑ → IsThetaNull (σ ∘ ψ) (σ ∘ ϑ)

def Bound : Prop :=
  ∀ (K : Type) [Field K] (ι : K →+* ℂ) (v : AbsoluteValue K ℝ) (ψ : ℚ_[p] → K)
    (ϑ : (n ⊕ n → ℚ_[p]) → K), IsThetaNull (ι ∘ ψ) (ι ∘ ϑ) → ∀ (j : ℕ) (m : ℝ),
    (∀ w, ‖w‖ ≤ p ^ (j + 2) → v (ϑ w) ≤ m) → ∀ y z, ‖z‖ ≤ p ^ (j + 1) →
      letI t := v p ^ (2 * Fintype.card n) * v (ϑ y) ^ (p ^ 2 - 1) * v (ϑ z)
      t ≤ p ^ (4 * Fintype.card n) * m ^ p ^ 2 ∧ (IsNonarchimedean v → t ≤ m ^ p ^ 2)

variable {p n} in
structure IsTateRepresentation (ϑ : (n ⊕ n → ℚ_[p]) → AlgebraicClosure ℚ)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) : Prop where
  tendsto : Tendsto ρ (𝓝 1) (𝓝 1)
  apply : ∀ᶠ σ in 𝓝 1, ∀ y, (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (ϑ y) = ϑ (act (ρ σ) y)

def TateRepresentation : Prop :=
  ∀ (ι : AlgebraicClosure ℚ →+* ℂ) (ψ : ℚ_[p] → ℂ) (ϑ : (n ⊕ n → ℚ_[p]) → AlgebraicClosure ℚ),
    IsThetaNull ψ (ι ∘ ϑ) → ∃ ρ, IsTateRepresentation ϑ ρ

def Faltings : Prop :=
  ∀ (ι : AlgebraicClosure ℚ →+* ℂ) (ψ ψ' : ℚ_[p] → ℂ) (ϑ : (n ⊕ n → ℚ_[p]) → AlgebraicClosure ℚ)
    (ϑ' : (n' ⊕ n' → ℚ_[p]) → AlgebraicClosure ℚ) τ u τ' u' ρ ρ' (φ : Matrix (n' ⊕ n') (n ⊕ n) ℤ_[p]),
    ϑ ≠ 0 → ϑ' ≠ 0 → HasPeriod ψ (ι ∘ ϑ) τ u → HasPeriod ψ' (ι ∘ ϑ') τ' u' →
    IsTateRepresentation ϑ ρ → IsTateRepresentation ϑ' ρ' → (∀ᶠ σ in 𝓝 1, φ * ρ σ = ρ' σ * φ) →
      u' * φ * u⁻¹ ∈ Submodule.span ℤ_[p]
        ((fun A : Matrix (n' ⊕ n') (n ⊕ n) ℤ => A.map (Int.cast : ℤ → ℤ_[p])) ''
          {A | A.map (Int.cast : ℤ → ℝ) * complexStructure τ =
            complexStructure τ' * A.map (Int.cast : ℤ → ℝ)})

end MainClauses.AnabelianReciprocity.Forms.Siegel
