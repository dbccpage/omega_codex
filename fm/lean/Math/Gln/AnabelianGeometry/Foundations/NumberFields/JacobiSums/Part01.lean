import Gln.AnabelianGeometry.Foundations.NumberFields.JacobiSums.Logarithm

noncomputable section

namespace PadicSections
namespace G
namespace BrumerPadicLogarithms

open NumberField Filter

def IsExpSeriesSum {Ω : Type} [NontriviallyNormedField Ω] (x U : Ω) : Prop := HasSum (fun j : ℕ => x ^ j / (j.factorial : Ω)) U
def B1 : Prop := ForCompleteUltrametricFields fun p Ω _ => (∀ x : Ω, ‖x‖ ≤ ‖(p : Ω)‖ ^ 2 → (∀ j : ℕ, ‖x ^ j / (j.factorial : Ω)‖ ≤ ‖(p : Ω)‖ ^ j) ∧ (∃ U, IsExpSeriesSum x U) ∧ ∀ y U V, ‖y‖ ≤ ‖(p : Ω)‖ ^ 2 → IsExpSeriesSum x U → IsExpSeriesSum y V → IsExpSeriesSum (x + y) (U * V)) ∧
  ∀ u x : Ω, IsPadicLogLimit p u x → ∀ᶠ k : ℕ in atTop, ‖(p : Ω) ^ k * x‖ ≤ ‖(p : Ω)‖ ^ 2 ∧ IsExpSeriesSum ((p : Ω) ^ k * x) (u ^ p ^ k)
def B2a : Prop := ∀ T S z : ℕ, ∃ h : ℕ → ℕ → ℚ, ∀ j : ℕ, ∃ m : ℤ, (j < T * S → m = 0) ∧ (z : ℚ) ^ j - ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range S, h t s * (j.descFactorial t * (s : ℚ) ^ (j - t)) = m
def B2 : Prop := ForCompleteUltrametricFields fun p Ω _ => ∀ (I : Type) [Fintype I] (c ψ U : I → Ω) (T S z : ℕ), (∀ i, ‖c i‖ ≤ 1 ∧ ‖ψ i‖ ≤ ‖(p : Ω)‖ ^ 2 ∧ IsExpSeriesSum (ψ i) (U i)) → (∀ t < T, ∀ s < S, ∑ i, c i * ψ i ^ t * U i ^ s = 0) →
  ‖∑ i, c i * U i ^ z‖ ≤ ‖(p : Ω)‖ ^ (T * S)
def B3 : Prop := ForCompleteUltrametricFields fun _ Ω _ => ∀ (L : Type) [Field L] [NumberField L] (σ : L →+* Ω) (a : 𝓞 L), ‖σ a‖ ≤ 1 ∧ (a ≠ 0 → 1 ≤ ‖σ a‖ * house (a : L) ^ Module.finrank ℚ L)
def AuxiliarySystemCoeff {R : Type} [CommRing R] {r Λ : ℕ} (D : ℕ) (b : Fin r → R) (w : Fin (r + 1) → R) (m : Fin r → ℕ) (s : ℕ) (k : Fin (r + 1) → Fin Λ) : R :=
  (∏ i, ((D : R) * (k i.castSucc : ℕ) + (k (Fin.last r) : ℕ) * b i) ^ m i) * (∏ i, w i ^ (k i : ℕ) * (D : R) ^ (Λ - k i)) ^ s
def B4 : Prop := ∀ (L : Type) [Field L] [NumberField L] (r D : ℕ) (b : Fin r → 𝓞 L) (w : Fin (r + 1) → 𝓞 L), ∃ c : ℕ, 1 ≤ c ∧ ∀ q M S₀ : ℕ, 1 ≤ q → 1 ≤ M → 1 ≤ S₀ → 2 * (M ^ r * S₀) ≤ (2 ^ q) ^ (r + 1) →
  ∃ P : (Fin (r + 1) → Fin (2 ^ q)) → 𝓞 L, P ≠ 0 ∧ ∀ m : Fin r → ℕ, (∀ i, m i < M) → ∀ s, (s < S₀ → ∑ k, P k * AuxiliarySystemCoeff D b w m s k = 0) ∧
    ∀ S, s < S → S₀ ≤ S → house ((∑ k, P k * AuxiliarySystemCoeff D b w m s k : 𝓞 L) : L) ^ Module.finrank ℚ L ≤ 2 ^ (c * (M * q + 2 ^ q * S))
def B5 : Prop := ∀ r c : ℕ, ∃ q : ℕ, 1 ≤ q ∧ 2 * ((((r + 1) * q + 1) * (4 * c * 2 ^ q)) ^ r * (2 * c * ((r + 1) * q + 1) * q + 1)) ≤ (2 ^ q) ^ (r + 1)
def BrumerCore : Prop := ForCompleteUltrametricFields fun p Ω _ => ∀ (L : Type) [Field L] [NumberField L] (σ : L →+* Ω) (r D : ℕ) (b : Fin r → 𝓞 L) (w : Fin (r + 1) → 𝓞 L) (u : Fin (r + 1) → Lˣ) (x : Fin (r + 1) → Ω), 1 ≤ D →
  (∀ i, (w i : L) = D * u i ∧ ‖x i‖ ≤ ‖(p : Ω)‖ ^ 2 ∧ IsExpSeriesSum (x i) (σ (u i))) → D * x (Fin.last r) = ∑ i, σ (b i) * x i.castSucc → ∃ e : Fin (r + 1) → ℤ, e ≠ 0 ∧ ∏ i, u i ^ e i = 1
def BrV : Prop := ForCompleteUltrametricFields fun p Ω _ => ∀ (L : Type) [Field L] [NumberField L] (σ : L →+* Ω) (I : Type) [Fintype I] (u : I → Lˣ) (c : I → L) (x : I → Ω) (v : Lˣ →* Multiplicative ℤ), (∀ i, IsPadicLogLimit p (σ (u i)) (x i)) →
  ∑ i, σ (c i) * x i = 0 → ∑ i, c i * ((Multiplicative.toAdd (v (u i)) : ℤ) : L) = 0
def BrumerAuxiliaryReduction : Prop := B1 → B2a → B2
def BrumerCoreReduction : Prop := B1 → B2 → B3 → B4 → B5 → BrumerCore
def BrumerFirstReduction : Prop := B1 → BrumerCore → BrS
def BrumerSecondReduction : Prop := BrS → BrV



end BrumerPadicLogarithms
end G
end PadicSections
