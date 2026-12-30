import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.CyclotomicStatements

namespace PadicSections
namespace G

def UnramifiedCharsFinite : Prop :=
  ∀ (p : ℕ) (ka E : Type) [Field ka] [Field E] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E (HE.Cl E) → ∀ r : ℕ, ∀ _ : Fact r.Prime, r ≠ p →
      ∀ x : GaloisClosureAutGroup E (HE.Cl E), x ∈ GeometricAutSubgroup p E (HE.Cl E) →
        ∀ N : Subgroup (GaloisClosureAutGroup E (HE.Cl E)), IsOpenNormalGalois N → ∀ c : ℕ,
          {ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)) | IsUnramifiedCharModPrimePow p r c N x ψ}.Finite

def TwistedFixedCharsBounded : Prop :=
  ∀ (p : ℕ) (ka E : Type) [Field ka] [Field E] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E (HE.Cl E) → ∀ r : ℕ, ∀ _ : Fact r.Prime, r ≠ p →
      ∀ x : GaloisClosureAutGroup E (HE.Cl E), x ∈ GeometricAutSubgroup p E (HE.Cl E) → IsProPrimeElement r x →
        ∀ N : Subgroup (GaloisClosureAutGroup E (HE.Cl E)), IsOpenNormalGalois N → ∀ s : GaloisClosureAutGroup E (HE.Cl E),
          ∀ hs : (∀ h : GaloisClosureAutGroup E (HE.Cl E), h ∈ GeometricSpanWith p N x ↔ s * h * s⁻¹ ∈ GeometricSpanWith p N x),
          ∀ b b' : ℤ_[r], b * b' = 1 → (∀ n : ℕ, 1 ≤ n → b ^ n ≠ 1) →
            (∀ (c : ℕ) (ζ : HE.Cl E), ζ ^ (r ^ c) = 1 → s ζ = ζ ^ (PadicInt.appr b c)) →
            ∃ C : ℕ, ∀ c : ℕ,
              Nat.card {ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)) //
                IsUnramifiedCharModPrimePow p r c N x ψ ∧ ∀ h : GeometricSpanWith p N x,
                  ψ h = ψ ⟨s * h * s⁻¹, (hs h).mp h.2⟩ ^ (PadicInt.appr b' c)} ≤ C

end G
end PadicSections
