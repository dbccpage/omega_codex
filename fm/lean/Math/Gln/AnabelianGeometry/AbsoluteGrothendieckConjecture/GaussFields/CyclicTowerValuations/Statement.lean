import Mathlib

namespace AbsoluteGrothendieck.GaussFields.CyclicTowerValuations

open Finset

universe u

def isNormBoundOn {Ω : Type u} [NormedField Ω] (S : Set Ω) (T : Ω → Ω) (ρ : ℝ) : Prop :=
  ∀ x ∈ S, ‖T x‖ ≤ ρ * ‖x‖

def isCyclicPTower {Ω : Type u} [NormedField Ω] (p : ℕ) (E : ℕ → Subfield Ω) (γ : Ω ≃+* Ω) : Prop :=
  (∀ x : Ω, ‖γ x‖ = ‖x‖) ∧
  (∀ n, E n ≤ E (n + 1)) ∧
  (∀ n, ∀ x ∈ E n, γ x ∈ E n) ∧
  (∀ n, ∀ x ∈ E n, (γ ^ (p ^ n)) x = x) ∧
  (∀ n, ∀ x ∈ E (n + 1), (γ ^ (p ^ n)) x = x → x ∈ E n)

def isStableTower {Ω : Type u} [NormedField Ω] (E : ℕ → Subfield Ω) : Prop :=
  ∀ n, ∃ (r : ℕ) (b : Fin r → Ω), (∀ i, b i ∈ E n ∧ ‖b i‖ = 1) ∧
    ∀ x ∈ E n, ∃ a : Fin r → Ω, (∀ i, a i ∈ E 0 ∧ ‖a i‖ ≤ ‖x‖) ∧ x = ∑ i, a i * b i

def actsTriviallyOnResidueFields {Ω : Type u} [NormedField Ω] (E : ℕ → Subfield Ω) (γ : Ω ≃+* Ω) : Prop :=
  ∀ n, ∀ x ∈ E n, ‖x‖ ≤ 1 → ‖γ x - x‖ < 1

def cyclicTowerPowEstimate : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] (p : ℕ), p.Prime → ‖(p : Ω)‖ = (p : ℝ)⁻¹ →
    ∀ (S : Subfield Ω) (g : Ω ≃+* Ω), (∀ x, ‖g x‖ = ‖x‖) → (∀ x ∈ S, g x ∈ S) →
    ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → isNormBoundOn (S : Set Ω) (fun x => g x - x) ρ →
      isNormBoundOn (S : Set Ω) (fun x => (g ^ p) x - x) (max (ρ ^ p) (p : ℝ)⁻¹)

def cyclicTowerNormEstimate : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] (p : ℕ)
    (S : Subfield Ω) (g : Ω ≃+* Ω), (∀ x, ‖g x‖ = ‖x‖) →
    ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → isNormBoundOn (S : Set Ω) (fun x => g x - x) σ →
    ∀ w ∈ S, ‖(∏ i ∈ range p, (g ^ i) w) - w ^ p‖ ≤ σ * ‖w‖ ^ p

def cyclicTowerFrobeniusEstimate : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] (p : ℕ), p.Prime → ‖(p : Ω)‖ = (p : ℝ)⁻¹ →
    ∀ (g : Ω ≃+* Ω), (∀ x, ‖g x‖ = ‖x‖) →
    ∀ w : Ω, ‖(g w - w) ^ p - (g (w ^ p) - w ^ p)‖ ≤ (p : ℝ)⁻¹ * ‖w‖ ^ p

def cyclicTowerRecursiveEstimate : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] (p : ℕ), p.Prime → ‖(p : Ω)‖ = (p : ℝ)⁻¹ →
    ∀ (E : ℕ → Subfield Ω) (γ : Ω ≃+* Ω), isCyclicPTower p E γ →
    ∀ (n : ℕ) (σ τ : ℝ), 0 ≤ σ → σ ≤ 1 →
      isNormBoundOn (E (n + 1) : Set Ω) (fun x => (γ ^ (p ^ n)) x - x) σ →
      isNormBoundOn (E n : Set Ω) (fun x => γ x - x) τ →
      ∀ w ∈ E (n + 1), ‖γ w - w‖ ^ p ≤ max (p : ℝ)⁻¹ (max σ τ) * ‖w‖ ^ p

def cyclicTowerBoundAttained : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] (p : ℕ)
    (E : ℕ → Subfield Ω) (γ : Ω ≃+* Ω), isCyclicPTower p E γ → isStableTower E → actsTriviallyOnResidueFields E γ →
    ∀ n, ∃ b ∈ E n, ‖b‖ = 1 ∧ ‖γ b - b‖ < 1 ∧ isNormBoundOn (E n : Set Ω) (fun x => γ x - x) ‖γ b - b‖

def cyclicTowerRamificationEstimate : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] (p : ℕ), p.Prime → ‖(p : Ω)‖ = (p : ℝ)⁻¹ →
    ∀ (E : ℕ → Subfield Ω) (γ : Ω ≃+* Ω), isCyclicPTower p E γ → isStableTower E → actsTriviallyOnResidueFields E γ →
    ∃ s : ℝ, (p : ℝ)⁻¹ ≤ s ∧ s < 1 ∧
      (∀ n, 2 ≤ n → ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ^ (p ^ (n - 2)) ≤ s ∧
        isNormBoundOn (E n : Set Ω) (fun x => γ x - x) ρ) ∧
      (∀ n, 3 ≤ n → isNormBoundOn (E n : Set Ω) (fun x => (γ ^ (p ^ (n - 1))) x - x) s)

def cyclicTowerTraceEstimate : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] (p : ℕ), p.Prime → ‖(p : Ω)‖ = (p : ℝ)⁻¹ →
    ∀ (E : ℕ → Subfield Ω) (γ : Ω ≃+* Ω), isCyclicPTower p E γ → isStableTower E → actsTriviallyOnResidueFields E γ →
    ∃ s : ℝ, (p : ℝ)⁻¹ ≤ s ∧ s < 1 ∧
      ∀ n, 2 ≤ n → isNormBoundOn (E n : Set Ω) (fun x => ∑ k ∈ range (p ^ n), (γ ^ k) x) (s ^ (n - 2))

def stableInertCyclicTowerContradiction : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] (p : ℕ), p.Prime → ‖(p : Ω)‖ = (p : ℝ)⁻¹ →
    ∀ (E : ℕ → Subfield Ω) (γ : Ω ≃+* Ω), isCyclicPTower p E γ → isStableTower E → actsTriviallyOnResidueFields E γ →
    ∀ a : ℕ, ¬ ∀ n, 2 ≤ n → ∃ x ∈ E n, ∃ w : Ω, ‖w‖ ≤ 1 ∧
      γ x - x = (p : Ω) ^ a + (p : Ω) ^ (a + n - 2) * w

end AbsoluteGrothendieck.GaussFields.CyclicTowerValuations
