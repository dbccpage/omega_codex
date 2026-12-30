import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.ConjugateCase

namespace PadicSections
namespace G

def CharBoundNoInnerConjugate : Prop :=
  ∀ (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E],
    IsFiniteFunctionFieldSetting p ka E A → ∀ r : ℕ, ∀ _ : Fact r.Prime, r ≠ p → ∀ x y : GaloisClosureAutGroup E A,
      x ∈ GeometricAutSubgroup p E A → x ≠ 1 → IsProPrimeElement r x →
        ∀ a : ℤ_[r], IsUnit a → (∀ n : ℕ, 1 ≤ n → a ^ n ≠ 1) → IsConjugateAdicPower r x y a →
          ∀ N : Subgroup (GaloisClosureAutGroup E A), IsOpenNormalGalois N →
            (∀ j : ℕ, 1 ≤ j → ∀ g ∈ GeometricSpanWith p N x, ¬ IsConjugateAdicPower r x g (a ^ j)) →
            ∃ e : ℕ, ∀ c : ℕ,
              ∀ ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)), IsUnramifiedCharModPrimePow p r c N x ψ →
                ψ ⟨x, geometricSpanWith_mem p N x⟩ ^ (r ^ e) = 1

theorem unramifiedCharValueBound_of_noInnerConjugate (hF : CharBoundNoInnerConjugate) : UnramifiedCharValueBound := by
  intro p ka E A _ _ _ _ _ hS r hr hrp x y hx h1 hpr a ha hroot hrel N hN
  by_cases hc : ∃ j : ℕ, 1 ≤ j ∧ ∃ g ∈ GeometricSpanWith p N x, IsConjugateAdicPower r x g (a ^ j)
  · obtain ⟨j, hj, g, hg, hgr⟩ := hc
    have hne : a ^ j ≠ 1 := hroot j hj
    exact unramifiedChar_pow_eq_one_of_conjugate_power p r x g N hpr (a ^ j) hne hg hgr
  · exact hF p ka E A hS r hr hrp x y hx h1 hpr a ha hroot hrel N hN
      (fun j hj g hg hgr => hc ⟨j, hj, g, hg, hgr⟩)

end G
end PadicSections
