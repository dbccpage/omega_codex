import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.Statements

namespace PadicSections
namespace G

def CharHasEigenvector : Prop :=
  ∀ (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E A → ∀ r : ℕ, r.Prime → r ≠ p → ∀ x : GaloisClosureAutGroup E A, x ∈ GeometricAutSubgroup p E A →
      ∀ N : Subgroup (GaloisClosureAutGroup E A), IsOpenNormalGalois N →
        ∀ χ : GeometricSpanWith p N x →* Multiplicative (ZMod r),
          (∀ h : GeometricSpanWith p N x, (h : GaloisClosureAutGroup E A) ∈ N → χ h = 1) →
          ∀ ζ : A, IsPrimitiveRoot ζ r → ∃ α : A, α ≠ 0 ∧ IsKummerCharOfRoot p N x r ζ α χ

def EigenvectorPowerLocalForm : Prop :=
  ∀ (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E A → ∀ r : ℕ, r.Prime → r ≠ p → ∀ x : GaloisClosureAutGroup E A, x ∈ GeometricAutSubgroup p E A →
      ∀ N : Subgroup (GaloisClosureAutGroup E A), IsOpenNormalGalois N →
        ∀ χ : GeometricSpanWith p N x →* Multiplicative (ZMod r), IsUnramifiedCharModPrime p r N x χ →
          ∀ ζ : A, IsPrimitiveRoot ζ r → ∀ α : A, α ≠ 0 → IsKummerCharOfRoot p N x r ζ α χ →
            IsLocallyUnitMulPow p N x r (α ^ r)

theorem unramifiedCharKummerForm_of_eigenvector (h1 : CharHasEigenvector) (h2 : EigenvectorPowerLocalForm) : UnramifiedCharKummerForm := by
  intro p ka E A _ _ _ _ _ hS r hr hrp x hx N hN χ hχ ζ hζ
  obtain ⟨α, hα0, hK⟩ := h1 p ka E A hS r hr hrp x hx N hN χ hχ.1 ζ hζ
  refine ⟨α ^ r, α, pow_ne_zero _ hα0, ?_, rfl,
    h2 p ka E A hS r hr hrp x hx N hN χ hχ ζ hζ α hα0 hK, hK⟩
  intro h
  rw [map_pow, hK h, mul_pow, ← pow_mul, mul_comm _ r, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

end G
end PadicSections
