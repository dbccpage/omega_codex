import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.Statements

namespace PadicSections
namespace G

section Vocab
variable (p : ℕ) {E A : Type} [Field E] [Field A] [Algebra E A]

def IsFixedByGeometricSpan (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A) (a : A) : Prop :=
  ∀ h : GeometricSpanWith p N x, (h : GaloisClosureAutGroup E A) a = a

def IsLocallyUnitMulPow (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A) (n : ℕ) (a : A) : Prop :=
  ∀ W : ValuationSubring A, W ≠ ⊤ → ∃ u : A, IsFixedByGeometricSpan p N x u ∧ u ≠ 0 ∧
    W.valuation (a * (u ^ n)⁻¹) = 1

def IsKummerCharOfRoot (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A) (n : ℕ) (ζ α : A)
    (φ : GeometricSpanWith p N x →* Multiplicative (ZMod n)) : Prop :=
  ∀ h : GeometricSpanWith p N x, (h : GaloisClosureAutGroup E A) α = ζ ^ (Multiplicative.toAdd (φ h)).val * α

end Vocab

def UnramifiedCharKummerForm : Prop :=
  ∀ (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E A → ∀ r : ℕ, r.Prime → r ≠ p → ∀ x : GaloisClosureAutGroup E A, x ∈ GeometricAutSubgroup p E A →
      ∀ N : Subgroup (GaloisClosureAutGroup E A), IsOpenNormalGalois N →
        ∀ χ : GeometricSpanWith p N x →* Multiplicative (ZMod r), IsUnramifiedCharModPrime p r N x χ →
          ∀ ζ : A, IsPrimitiveRoot ζ r → ∃ f α : A, f ≠ 0 ∧ IsFixedByGeometricSpan p N x f ∧ α ^ r = f ∧
            IsLocallyUnitMulPow p N x r f ∧ IsKummerCharOfRoot p N x r ζ α χ

def LocallyUnitMulPowDivisible : Prop :=
  ∀ (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E A → ∀ r : ℕ, r.Prime → r ≠ p → ∀ x : GaloisClosureAutGroup E A, x ∈ GeometricAutSubgroup p E A →
      ∀ N : Subgroup (GaloisClosureAutGroup E A), IsOpenNormalGalois N → ∀ f : A, f ≠ 0 → IsFixedByGeometricSpan p N x f →
        IsLocallyUnitMulPow p N x r f → ∀ c : ℕ, 1 ≤ c → ∃ w : A, w ≠ 0 ∧ IsFixedByGeometricSpan p N x w ∧
          IsLocallyUnitMulPow p N x (r ^ c) (f * w ^ r)

def UnramifiedKummerCharExists : Prop :=
  ∀ (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E A → ∀ r : ℕ, r.Prime → r ≠ p → ∀ x : GaloisClosureAutGroup E A, x ∈ GeometricAutSubgroup p E A →
      ∀ N : Subgroup (GaloisClosureAutGroup E A), IsOpenNormalGalois N → ∀ c : ℕ, 1 ≤ c → ∀ g α ζ : A, g ≠ 0 →
        IsFixedByGeometricSpan p N x g → IsLocallyUnitMulPow p N x (r ^ c) g → α ^ (r ^ c) = g →
          IsPrimitiveRoot ζ (r ^ c) → ∃ ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)),
            IsKummerCharOfRoot p N x (r ^ c) ζ α ψ ∧ IsUnramifiedCharModPrimePow p r c N x ψ

end G
end PadicSections
