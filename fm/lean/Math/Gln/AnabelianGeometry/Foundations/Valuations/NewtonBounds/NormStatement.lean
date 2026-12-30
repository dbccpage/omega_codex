import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.NewtonBounds.Defs

noncomputable section

namespace PadicSections
namespace G
namespace NewtonIdentityNorm

open Finset

variable (K : Type) [NormedField K] [IsUltrametricDist K]

def NewtonN : Prop :=
  ∀ (r s N : ℕ) (a : Fin r → K) (b : Fin s → K) (ε : ℝ),
    (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) →
    (∀ i, 1 ≤ i → i ≤ N → ‖NewtonIdentityPowerSums.ps a i - NewtonIdentityPowerSums.ps b i‖ ≤ ε) →
    ∀ k, k ≤ N → ‖(k.factorial : K) * (NewtonIdentityPowerSums.es a k - NewtonIdentityPowerSums.es b k)‖ ≤ ε

def TargetN : Prop :=
  ∀ (a : Fin 2 → K) (μ : K) (ρ ε : ℝ),
    (∀ i, ‖a i‖ ≤ 1) → ‖μ‖ = ρ →
    (∀ i, 1 ≤ i → i ≤ 2 → ‖NewtonIdentityPowerSums.ps a i - μ ^ i‖ ≤ ε) →
    ε < ‖(2 : K)‖ * ρ ^ 2 → ∃ j, ‖a j‖ = ρ

def FinalN : Prop :=
  ∀ (r s r' : ℕ) (a : Fin r → K) (b : Fin s → K) (γ ρ ε : ℝ),
    r ≤ r' → s ≤ r' → ρ ≤ 1 → ρ < γ →
    (∃ j, ‖a j‖ = ρ) → (∀ i, γ ≤ ‖b i‖) →
    (∀ k, k ≤ r' → ‖(k.factorial : K) * (NewtonIdentityPowerSums.es a k - NewtonIdentityPowerSums.es b k)‖ ≤ ε) →
    ε < ‖(r'.factorial : K)‖ * ρ ^ r' → False

def EndN : Prop :=
  ∀ (r s r' : ℕ) (a : Fin r → K) (aV : Fin 2 → K) (μ : K) (b : Fin s → K) (γ ρ ε : ℝ),
    r ≤ r' → s ≤ r' → 2 ≤ r' → ρ ≤ 1 → ρ < γ →
    (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖aV i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) → (∀ i, γ ≤ ‖b i‖) →
    (∀ j, ‖aV j‖ = ρ → ∃ i, ‖a i‖ = ρ) → ‖μ‖ = ρ →
    (∀ i, 1 ≤ i → i ≤ 2 → ‖NewtonIdentityPowerSums.ps aV i - μ ^ i‖ ≤ ε) →
    (∀ i, 1 ≤ i → i ≤ r' → ‖NewtonIdentityPowerSums.ps a i - NewtonIdentityPowerSums.ps b i‖ ≤ ε) →
    ε < ‖(r'.factorial : K)‖ * ρ ^ r' → False

end NewtonIdentityNorm
end G
end PadicSections
