import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.NoPowerCase
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

namespace PadicSections
namespace G

def CharBoundNoPowerInSpanOverClosure : Prop :=
  ∀ (p : ℕ) (ka E : Type) [Field ka] [Field E] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E (HE.Cl E) → ∀ r : ℕ, ∀ _ : Fact r.Prime, r ≠ p →
      ∀ x y : GaloisClosureAutGroup E (HE.Cl E), x ∈ GeometricAutSubgroup p E (HE.Cl E) → x ≠ 1 → IsProPrimeElement r x →
        ∀ a : ℤ_[r], IsUnit a → (∀ n : ℕ, 1 ≤ n → a ^ n ≠ 1) → IsConjugateAdicPower r x y a →
          ∀ N : Subgroup (GaloisClosureAutGroup E (HE.Cl E)), IsOpenNormalGalois N →
            (∀ j : ℕ, 1 ≤ j → y ^ j ∉ GeometricSpanWith p N x) →
            ∃ e : ℕ, ∀ c : ℕ,
              ∀ ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)), IsUnramifiedCharModPrimePow p r c N x ψ →
                ψ ⟨x, geometricSpanWith_mem p N x⟩ ^ (r ^ e) = 1

def CharBoundClosureTransport : Prop := CharBoundNoPowerInSpanOverClosure → CharBoundNoPowerInSpan

def PowerActsByCyclotomicChar : Prop :=
  ∀ (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E A → ∀ r : ℕ, ∀ _ : Fact r.Prime, r ≠ p → ∀ x y : GaloisClosureAutGroup E A,
      x ∈ GeometricAutSubgroup p E A → x ≠ 1 → IsProPrimeElement r x → ∀ a : ℤ_[r], IsConjugateAdicPower r x y a →
        ∃ j : ℕ, 1 ≤ j ∧ ∀ (c : ℕ) (ζ : A), ζ ^ (r ^ c) = 1 →
          (y ^ j) ζ = ζ ^ (PadicInt.appr (a ^ j) c)

def NormalizerDynamicsCharBound : Prop :=
  ∀ (p : ℕ) (ka E : Type) [Field ka] [Field E] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E (HE.Cl E) → ∀ r : ℕ, ∀ _ : Fact r.Prime, r ≠ p →
      ∀ x : GaloisClosureAutGroup E (HE.Cl E), x ∈ GeometricAutSubgroup p E (HE.Cl E) → IsProPrimeElement r x →
        ∀ N : Subgroup (GaloisClosureAutGroup E (HE.Cl E)), IsOpenNormalGalois N → ∀ s : GaloisClosureAutGroup E (HE.Cl E),
          ∀ hs : (∀ h : GaloisClosureAutGroup E (HE.Cl E), h ∈ GeometricSpanWith p N x ↔ s * h * s⁻¹ ∈ GeometricSpanWith p N x),
          ∀ b b' : ℤ_[r], b * b' = 1 → (∀ n : ℕ, 1 ≤ n → b ^ n ≠ 1) →
            (∀ (c : ℕ) (ζ : HE.Cl E), ζ ^ (r ^ c) = 1 → s ζ = ζ ^ (PadicInt.appr b c)) →
            ∃ e : ℕ, ∀ c : ℕ,
              ∀ ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)), IsUnramifiedCharModPrimePow p r c N x ψ →
                ∃ ψ' : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)), IsUnramifiedCharModPrimePow p r c N x ψ' ∧
                  ∀ h : GeometricSpanWith p N x, ψ h ^ (r ^ e) * ψ' h =
                    ψ' ⟨s * h * s⁻¹, (hs h).mp h.2⟩ ^ (PadicInt.appr b' c)

end G
end PadicSections
