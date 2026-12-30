import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.NonConjugateCase
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.PowerRelationIterates

namespace PadicSections
namespace G

def CharBoundNoPowerInSpan : Prop :=
  ∀ (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E A → ∀ r : ℕ, ∀ _ : Fact r.Prime, r ≠ p → ∀ x y : GaloisClosureAutGroup E A,
      x ∈ GeometricAutSubgroup p E A → x ≠ 1 → IsProPrimeElement r x →
        ∀ a : ℤ_[r], IsUnit a → (∀ n : ℕ, 1 ≤ n → a ^ n ≠ 1) → IsConjugateAdicPower r x y a →
          ∀ N : Subgroup (GaloisClosureAutGroup E A), IsOpenNormalGalois N →
            (∀ j : ℕ, 1 ≤ j → y ^ j ∉ GeometricSpanWith p N x) →
            ∃ e : ℕ, ∀ c : ℕ,
              ∀ ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)), IsUnramifiedCharModPrimePow p r c N x ψ →
                ψ ⟨x, geometricSpanWith_mem p N x⟩ ^ (r ^ e) = 1

theorem charBoundNoInnerConjugate_of_noPowerInSpan (hF : CharBoundNoPowerInSpan) : CharBoundNoInnerConjugate := by
  intro p ka E A _ _ _ _ _ hS r hr hrp x y hx h1 hpr a ha hroot hrel N hN hno
  exact hF p ka E A hS r hr hrp x y hx h1 hpr a ha hroot hrel N hN
    (fun j hj hmem => hno j hj (y ^ j) hmem (powerRelation_pow hpr hrel j))

theorem powerRelationKilledByUnramified_of_noPowerInSpan (hL : UnramifiedCharLifting) (hF : CharBoundNoPowerInSpan) : PowerRelationKilledByUnramified :=
  powerRelationKilledByUnramified_of_lifting_of_bound hL (unramifiedCharValueBound_of_noInnerConjugate (charBoundNoInnerConjugate_of_noPowerInSpan hF))

end G
end PadicSections
