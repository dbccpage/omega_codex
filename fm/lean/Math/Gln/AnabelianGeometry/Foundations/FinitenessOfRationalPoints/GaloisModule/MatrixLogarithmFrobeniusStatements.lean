import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.PrimitiveModuleWeilPairing

open Matrix

namespace PadicSections
namespace B

def InnerModuleThreeIndependent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Γ : Type) [Group Γ]
    (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p])), InnerModuleRepresentationData p g Γ ρ Wl →
    ∃ u : Fin 3 → (Fin g × Bool → ℤ_[p]), (∀ k, u k ∈ Wl) ∧ LinearIndependent ℤ_[p] u

def InnerModuleNonscalar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Γ : Type) [Group Γ]
    (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Wl : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p])), InnerModuleRepresentationData p g Γ ρ Wl →
    ∀ (A₀ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (c : ℤ_[p]), c ≠ 0 →
      (∀ u ∈ Wl, A₀ *ᵥ u = c • u) →
      ∃ (h₁ : Γ) (A₁ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]), IsFirstOrderLogarithm ρ h₁ A₁ ∧
        ∃ u ∈ Wl, LinearIndependent ℤ_[p] ![A₀ *ᵥ u, A₁ *ᵥ u]

theorem kummerModuleRankGeThree_of_independent_nonscalar (ha : InnerModuleThreeIndependent) (hb : InnerModuleNonscalar) : InnerRankGeThreeNonscalar :=
  fun p _ g Γ _ ρ Wl h => ⟨ha p g Γ ρ Wl h, hb p g Γ ρ Wl h⟩

def PadicMatrixLogarithm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ_[p]),
    ∃ A : Matrix ι ι ℤ_[p], ∀ n, 1 ≤ n → ∃ M' : Matrix ι ι ℤ_[p],
      (1 + (p : ℤ_[p]) • M) ^ (p ^ n) = 1 + (p : ℤ_[p]) ^ n • A + (p : ℤ_[p]) ^ (2 * n) • M'

def CyclotomicFrobeniusExtension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), Nat.Coprime n p →
    ∃ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∀ z : PadicAlgCl p, z ^ n = 1 → τ z = z ^ p

def CompactActionSaturatedCocycle : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Type) [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (ρ : Γ →* Matrix ι ι ℤ_[p]), Continuous ρ →
  ∀ Dt : Matrix ι ι ℤ_[p], (∀ γ, Dt * ρ γ = ρ γ * Dt) →
  ∀ Tp : Submodule ℤ_[p] (ι → ℤ_[p]), (∀ γ, ∀ v ∈ Tp, ρ γ *ᵥ v ∈ Tp) →
    (∀ v, (p : ℤ_[p]) • v ∈ Tp → v ∈ Tp) →
  ∀ P : Subgroup Γ, (ρ '' (P : Set Γ)).Finite → Nat.Coprime (Nat.card (ρ '' (P : Set Γ))) p →
    (∀ φ : Matrix ι ι ℤ_[p] →+ (ι → ZMod p),
      (∀ X, φ X ∈ Set.range fun v : Tp => fun i => PadicInt.toZMod ((v : ι → ℤ_[p]) i)) →
      (∀ σ ∈ P, ∀ X, φ (ρ σ * X * ρ σ⁻¹) = (ρ σ).map PadicInt.toZMod *ᵥ φ X) →
      ∀ X, X * Dt = Dt * X → φ X = 0) →
  ∀ c : Γ → (ι → ℤ_[p]), Continuous c → (∀ g h, c (g * h) = c g + ρ g *ᵥ c h) →
    (∀ g, c g ∈ Tp) → (∀ g, ρ g = 1 → c g = 0) →
    ∃ t ∈ Tp, ∀ g, (∃ M, ρ g = 1 + (p : ℤ_[p]) • M) → c g = ρ g *ᵥ t - t

end B
end PadicSections
