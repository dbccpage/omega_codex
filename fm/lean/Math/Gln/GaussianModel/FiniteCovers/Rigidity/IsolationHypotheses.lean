import Gln.GaussianModel.FiniteCovers.Defs

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations Filter

def Typical (C : ℝ) (t : Nat.Primes → ℝ) (ξ x : ℝ) : Prop :=
  ∃ s : Finset Nat.Primes, (∀ q ∈ s, |Real.log q - ξ| ≤ C ∧ x ≤ t q) ∧ C⁻¹ ≤ ∑ q ∈ s, Real.log q / q

theorem Typical.mono {C C' ξ x x' : ℝ} {t} (h : Typical C t ξ x) (c : 0 < C) (l : C ≤ C') (k : x' ≤ x) : Typical C' t ξ x' :=
  let ⟨s, a, b⟩ := h
  ⟨s, fun q m => ⟨(a q m).1.trans l, k.trans (a q m).2⟩, (inv_anti₀ c l).trans b⟩

structure NotIsolated (C : ℝ) (t : Nat.Primes → ℕ → ℝ) : Prop where
  pos : 0 < C
  primes : ∀ ε > 0, ∀ᶠ ξ in atTop, ∀ s : Finset Nat.Primes,
    (∀ p ∈ s, |Real.log p - ξ| ≤ 1 ∧ ¬Typical C (t · 1) (Real.log p) (t p 1 / C)) → ∑ p ∈ s, Real.log p / p ≤ ε
  powers : ∀ᶠ p : Nat.Primes in cofinite, ∀ ε > 0, ∀ᶠ r : ℕ in atTop, Typical C (t · 1) (r * Real.log p) (t p r / Real.exp (ε * r))

def Rep.NotIsolated {Z : Flow} (R : Rep Z) (Λ : Local Z) : Prop :=
  ∀ σ : ℂ →+* ℂ, ∃ C, FiniteCoverTheory.NotIsolated C fun p r => ‖σ (R.tr (Λ.cls p ^ r))‖

end FiniteCoverTheory
