import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.Defs
noncomputable section
open Classical NumberField
namespace PadicSections.G.HenniartAlgebraicCharacters
open PadicSections.G.SectionDatumSenTheory
abbrev Qb := AlgebraicClosure ℚ
def IsIntegerWithBoundedConjugates (K : IntermediateField ℚ Qb) (t : ℝ) (a : Qb) : Prop := a ∈ K ∧ IsIntegral ℤ a ∧ ∀ σ : Qb →+* ℂ, ‖σ a‖ ≤ t
def HasShrinkingSteps {l d : ℕ} [Fact l.Prime] (c : ℕ) (F : (Fin d → ℕ) → ℂ_[l]) : Prop :=
  ∀ (i : Fin d) (n : ℕ) (x : Fin d → ℕ), ‖(fwdDiff (Pi.single i 1))^[n] F x‖ ≤ (l : ℝ) ^ ((c : ℤ) - n)
def M1 : Prop := ∀ (l d c B : ℕ) [Fact l.Prime] (F : (Fin d → ℕ) → ℂ_[l]), HasShrinkingSteps c F → (∀ x, (∀ i, x i < B) → F x = 0) →
  ∀ x, ‖F x‖ ≤ (l : ℝ) ^ ((c : ℤ) - B)
def M2 : Prop := ∀ (l d D : ℕ) [Fact l.Prime] (f : (Fin d → ℕ) → ℂ_[l]) (P : MvPolynomial (Option (Fin d)) ℤ), HasShrinkingSteps 0 f → (∀ i, P.degreeOf i < D) →
  HasShrinkingSteps D fun x => MvPolynomial.aeval (fun i => Option.elim i (f x) fun i => (x i : ℂ_[l])) P
def PadicLiouvilleInequality₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* ℂ_[l]) (K : IntermediateField ℚ Qb) (t : ℝ) (a : Qb), FiniteDimensional ℚ K → IsIntegerWithBoundedConjugates K t a → a ≠ 0 →
  1 ≤ ‖j a‖ * t ^ Module.finrank ℚ K
def AlgebraicValuesCoreProperty : Prop := ∀ (l d c : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (j : Qb →+* ℂ_[l]) (a : (Fin d → ℕ) → Qb), HasShrinkingSteps 0 (j ∘ a) → (∀ x, j (a x) ∈ k.1) →
  (∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (B : ℕ) x, (∀ i, x i ≤ B) → ∃ K : IntermediateField ℚ Qb, FiniteDimensional ℚ K ∧
    (Module.finrank ℚ K : ℝ) ≤ C * (B + 2) ^ ε ∧ IsIntegerWithBoundedConjugates K ((B + 2) ^ c) (a x)) →
  ∃ P : MvPolynomial (Option (Fin d)) ℤ, P ≠ 0 ∧ ∀ x, MvPolynomial.aeval (fun i => Option.elim i (a x) fun i => (x i : Qb)) P = 0
def FewPrimeFactorsBound : Prop := ∀ (L : Type) [Field L] [NumberField L], ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ I : Ideal (𝓞 L), I ≠ ⊥ →
  (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors I).toFinset.card ≤ C * (Ideal.absNorm I : ℝ) ^ ε
def IsCongruenceCharacter {l : ℕ} [Fact l.Prime] {L : Type} [Field L] (N : ℕ) (f : 𝓞 L → ℂ_[l]) : Prop := (∀ ν μ, f (ν * μ) = f ν * f μ) ∧ f 1 = 1 ∧
  ∀ ε > (0 : ℝ), ∃ i : ℕ, ∀ ν μ, (N : 𝓞 L) ∣ ν - 1 → (N : 𝓞 L) ^ i ∣ ν - μ → ‖f ν - f μ‖ ≤ ε
def CongruenceCharacterAnalyticity : Prop := ∀ (l N d : ℕ) [Fact l.Prime] (L : Type) [Field L] [NumberField L] (f : 𝓞 L → ℂ_[l]) (ω : Fin d → 𝓞 L), N ≠ 0 → l ∣ N → IsCongruenceCharacter N f →
  ∃ a > (0 : ℕ), (∀ ε > (0 : ℝ), ∃ i : ℕ, ∀ ν μ, (N : 𝓞 L) ^ a ∣ ν - 1 → (N : 𝓞 L) ^ a * l ^ i ∣ ν - μ → ‖f ν - f μ‖ ≤ ε) ∧
    HasShrinkingSteps 0 fun x : Fin d → ℕ => f (1 + (N : 𝓞 L) ^ a * ∑ i, (x i : 𝓞 L) * ω i)
def TraceFunctionMainStatement : Prop := ∀ (l N c : ℕ) [Fact l.Prime] (L : Type) [Field L] [NumberField L] (k : FinitePadicSubfield l) (j : Qb →+* ℂ_[l]) (E : IntermediateField ℚ Qb)
    (φ : Ideal (𝓞 L) →* Qb), N ≠ 0 → l ∣ N → FiniteDimensional ℚ E → IsCongruenceCharacter N (fun ν : 𝓞 L => j (φ (Ideal.span {ν}))) →
  (∀ 𝔭 : Ideal (𝓞 L), 𝔭.IsMaximal → (N : 𝓞 L) ∉ 𝔭 → j (φ 𝔭) ∈ k.1 ∧ IsIntegerWithBoundedConjugates ⊤ ((Ideal.absNorm 𝔭 : ℝ) ^ c) (φ 𝔭) ∧ ∃ s ∈ E, ∃ t ∈ E, φ 𝔭 ^ 2 = s * φ 𝔭 + t) →
  ∃ (i a : ℕ) (n : (L →+* Qb) → ℤ), 0 < i ∧ ∀ ν : 𝓞 L, (N : 𝓞 L) ^ (a + 1) ∣ ν - 1 → φ (Ideal.span {ν}) ^ i = ∏ τ, τ (ν : L) ^ n τ
end PadicSections.G.HenniartAlgebraicCharacters
