import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.WhittakerGrowth

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def JacobiTrudiPieriRule : Prop := ∀ (J : ℕ) (R : Type) [CommRing R] (t : ℕ → R) (h : ℤ → R), t 0 = 1 → (∀ n < 0, h n = 0) → h 0 = 1 → (∀ n : ℤ, 0 < n → ∑ i ∈ Finset.range (J + 1), (-1) ^ i * t i * h (n - (i : ℤ)) = 0) → ∀ μ : Fin J → ℤ, 0 ≤ μ → ∀ i ≤ J,
  ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin J)), (Matrix.of fun a c : Fin J => h ((μ a + if a ∈ I then 1 else 0) - (a.val : ℤ) + (c.val : ℤ))).det = t i * (Matrix.of fun a c : Fin J => h (μ a - (a.val : ℤ) + (c.val : ℤ))).det
def RecurrentVectorSequenceGrowth : Prop := ∀ (J : ℕ) (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (T : ℕ → Module.End ℂ E) (ρ₀ ρ : ℝ), 0 ≤ ρ₀ → ρ₀ < ρ → T 0 = 1 → (∀ i j, Commute (T i) (T j)) →
  (∀ ψ ≠ 0, ∀ τ : ℕ → ℂ, (∀ i ≤ J, T i ψ = τ i • ψ) → ∀ b : ℂ, ∑ i ∈ Finset.range (J + 1), (-1) ^ i * τ i * b ^ (J - i) = 0 → ‖b‖ ≤ ρ₀) →
  ∀ x : ℕ → E, (∀ n, ∑ i ∈ Finset.range (J + 1), ((-1 : ℂ) ^ i) • T i (x (n + J - i)) = 0) → ∀ l : E →ₗ[ℂ] ℂ, ∃ K : ℝ, ∀ n, ‖l (x n)‖ ≤ K * ρ ^ n

end GeneralLinearForms.EigenvectorFromZeros
