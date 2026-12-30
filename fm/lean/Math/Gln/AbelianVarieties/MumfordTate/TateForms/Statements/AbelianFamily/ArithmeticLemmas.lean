import Mathlib

noncomputable section
namespace MumfordTateTateForms.LG

def Free {p : ℕ} [Fact p.Prime] (x : ℂ_[p]) (s ρ : ℕ) : Prop :=
  ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ s → (∀ k, |P.coeff k| ≤ 2 ^ s) → ((p : ℝ) ^ ρ)⁻¹ ≤ ‖Polynomial.aeval x P‖
def ScaleProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (x : ℂ_[p]), ‖x‖ ≤ 1 → Transcendental ℚ x → ∃ᶠ s in Filter.atTop, Free x s (s ^ 4)
def SingleFormStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : IntermediateField ℚ_[p] ℂ_[p]) (x : ℂ_[p]) (s ρ₀ ρ Λ D : ℕ), FiniteDimensional ℚ_[p] k → x ∈ k →
  ‖x‖ ≤ 1 → Free x s ρ₀ → Λ ≤ s → 2 ^ ((s + 2) * Λ * D) * p ^ (Module.finrank ℚ_[p] k * ρ₀) < p ^ (Module.finrank ℚ_[p] k * ρ) →
  ∃ θ : Fin D → ℂ_[p], (∀ i, θ i ∈ k ∧ ‖θ i‖ ≤ 1) ∧ ∀ c : Fin D × Fin Λ → ℤ, (∀ a, |c a| ≤ 2 ^ s) →
    ‖∑ a, θ a.1 * c a * x ^ (a.2 : ℕ)‖ ≤ ((p : ℝ) ^ ρ)⁻¹ → c = 0
def DerivationCutProperty : Prop := ∀ (A M : Type) [CommRing A] [Algebra ℚ A] [AddCommGroup M] [Module A M] (δ : Derivation ℚ A A) (N : M →+ M) (t x : A)
  (j : ℕ) (s f : M), δ t = 1 → δ x = 0 → (∀ a m, N (a • m) = δ a • m + a • N m) → N f = 0 → (∃ u, f - s = (t - x) • u) → ∃ u,
    f - ∑ m ∈ Finset.range j, x ^ m • ∑ a ∈ Finset.Ico m j, (algebraMap ℚ A (a.choose m / a.factorial) * (-t) ^ (a - m)) • N^[a] s = (t - x) ^ j • u
def Low {V : Type} (s : ℕ) (P : MvPolynomial V ℤ) : Prop := P.totalDegree ≤ s ∧ ∀ μ, |P.coeff μ| ≤ 2 ^ s
def ApproximatingTowers : Prop := ∀ (j B : ℕ) (V : Type) [Fintype V], ∀ᶠ κ : ℕ in Filter.atTop, ∀ F : MvPolynomial V ℤ, Low (κ ^ B) F →
  ∃ F' : MvPolynomial (V ⊕ Option V × Fin B) ℤ, Low (κ ^ 3) F' ∧ ∀ (A : Type) [CommRing A] (𝔪 : Ideal A) (w : V → A) (o : Option V × Fin B → A),
    (∀ v u, o (v, u) - v.elim 2 w ^ κ ^ (u + 1 : ℕ) ∈ 𝔪) → MvPolynomial.aeval (Sum.elim w o) F' - MvPolynomial.aeval w F ∈ 𝔪 ^ j
def EulerProductNewtonIdentity : Prop := ∀ (j : ℕ) (V : Type) (P : Polynomial (MvPolynomial V ℤ)), ∃ F : MvPolynomial (V ⊕ Bool) ℤ,
  ∀ (A : Type) [CommRing A] (𝔪 : Ideal A) (w : V → A) (a o o' : A), P.eval₂ (MvPolynomial.aeval w).toRingHom a ∈ 𝔪 ^ j → o - a ∈ 𝔪 →
    o' * P.derivative.eval₂ (MvPolynomial.aeval w).toRingHom a - 1 ∈ 𝔪 → MvPolynomial.aeval (Sum.elim w fun c => cond c o o') F - a ∈ 𝔪 ^ j
def DegreeOnePlacePrimes : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ c > (0 : ℝ), ∀ᶠ X : ℕ in Filter.atTop, ∃ Q ∈ Set.Icc X (X ^ 2),
  c * Q / Real.log Q ≤ Set.ncard {q ∈ Set.Icc Q (2 * Q) | q.Prime ∧ Nonempty (NumberField.RingOfIntegers K →+* ZMod q)}
def GaussPolycircleCoefficientBound : Prop := ∀ (p n : ℕ) [Fact p.Prime] (c : (Fin n →₀ ℕ) → ℂ_[p]) (w : ℂ_[p]) (M : ℝ), w ≠ 0 →
  (∀ x : Fin n → ℂ_[p], (∀ i, ‖x i‖ ≤ ‖w‖) → ∃ s, HasSum (fun d => c d * ∏ i, x i ^ d i) s ∧ ‖s‖ ≤ M) → ∀ d, ‖c d‖ * ‖w‖ ^ d.degree ≤ M

end MumfordTateTateForms.LG
