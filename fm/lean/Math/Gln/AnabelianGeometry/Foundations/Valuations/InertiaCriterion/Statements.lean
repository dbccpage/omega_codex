import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Statements

namespace PadicSections
namespace G

section Vocab
variable (p : ℕ) {E A : Type} [Field E] [Field A] [Algebra E A]

def IsOpenNormalGalois (N : Subgroup (GaloisClosureAutGroup E A)) : Prop :=
  N.Normal ∧ ∃ s : Finset A, ∀ g : GaloisClosureAutGroup E A, (∀ a ∈ s, g a = a) → g ∈ N

def GeometricSpanWith (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A) : Subgroup (GaloisClosureAutGroup E A) :=
  Subgroup.closure (insert x ((N ⊓ GeometricAutSubgroup p E A : Subgroup (GaloisClosureAutGroup E A)) : Set (GaloisClosureAutGroup E A)))

theorem geometricSpanWith_mem (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A) : x ∈ GeometricSpanWith p N x :=
  Subgroup.subset_closure (Set.mem_insert x _)

def IsUnramifiedCharModPrime (r : ℕ) (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A)
    (χ : GeometricSpanWith p N x →* Multiplicative (ZMod r)) : Prop :=
  (∀ h : GeometricSpanWith p N x, (h : GaloisClosureAutGroup E A) ∈ N → χ h = 1) ∧
    ∀ h : GeometricSpanWith p N x, ∀ W : ValuationSubring A, W ≠ ⊤ → IsInertiaElement (h : GaloisClosureAutGroup E A) W → χ h = 1

def KilledByUnramifiedChars (r : ℕ) (x : GaloisClosureAutGroup E A) : Prop :=
  ∀ N : Subgroup (GaloisClosureAutGroup E A), IsOpenNormalGalois N → ∀ χ : GeometricSpanWith p N x →* Multiplicative (ZMod r),
    IsUnramifiedCharModPrime p r N x χ → χ ⟨x, geometricSpanWith_mem p N x⟩ = 1

end Vocab

def KilledElementInInertia : Prop :=
  ∀ (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E A → ∀ r : ℕ, r.Prime → r ≠ p → ∀ x : GaloisClosureAutGroup E A,
      x ∈ GeometricAutSubgroup p E A → x ≠ 1 → IsProPrimeElement r x → KilledByUnramifiedChars p r x →
        ∃ W : ValuationSubring A, W ≠ ⊤ ∧ IsInertiaElement x W

def PowerRelationKilledByUnramified : Prop :=
  ∀ (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E A → ∀ r : ℕ, ∀ _ : Fact r.Prime, r ≠ p → ∀ x y : GaloisClosureAutGroup E A,
      x ∈ GeometricAutSubgroup p E A → x ≠ 1 → IsProPrimeElement r x →
        ∀ a : ℤ_[r], IsUnit a → (∀ n : ℕ, 1 ≤ n → a ^ n ≠ 1) → IsConjugateAdicPower r x y a →
          KilledByUnramifiedChars p r x

theorem inertiaOfPowerRelation_of_inertia_of_characters (hC : KilledElementInInertia) (hK : PowerRelationKilledByUnramified) (p : ℕ) (ka E A : Type)
    [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]
    (hS : IsFiniteFunctionFieldSetting p ka E A) (r : ℕ) [hr : Fact r.Prime] (hrp : r ≠ p) : InertiaOfPowerRelation p E A r := by
  intro x y hx h1 hpr a ha hroot hrel
  exact hC p ka E A hS r hr.out hrp x hx h1 hpr
    (hK p ka E A hS r hr hrp x y hx h1 hpr a ha hroot hrel)

end G
end PadicSections
