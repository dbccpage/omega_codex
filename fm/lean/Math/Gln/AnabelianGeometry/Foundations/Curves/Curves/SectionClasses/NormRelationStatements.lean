import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.LimitStatements

noncomputable section

open Filter

namespace PadicSections
namespace K

universe u v

structure S4NormHyp {P : Type u} [AddCommGroup P] {Γ : Type v} [LinearOrderedCommGroupWithZero Γ]
    (J1 : AddSubgroup P) (NLe : P → Γ → Prop) (p : ℕ) (pn : Γ) : Prop where
  mem : ∀ a r, NLe a r → a ∈ J1
  mono : ∀ a r r', NLe a r → r ≤ r' → NLe a r'
  lin : ∀ a b r (m m' : ℤ), NLe a r → NLe b r → r ≤ 1 → NLe (m • a + m' • b) r
  n1 : ∀ a r, NLe a r → NLe (p • a) (max (pn * r) (r ^ 2))
  lt1 : ∀ a ∈ J1, ∃ r < 1, NLe a r
  zero : ∀ a, NLe a 0 → a = 0
  cl : ∀ a, (∀ ε : Γ, ε ≠ 0 → ∃ r < ε, NLe a r) → NLe a 0

def RelationalNormBoundOverP : Prop := ∀ (P : Type u) [AddCommGroup P] (Γ : Type v)
  [LinearOrderedCommGroupWithZero Γ] (J1 Jw : AddSubgroup P) (NLe : P → Γ → Prop) (p N' : ℕ)
  (r pn : Γ), S4NormHyp J1 NLe p pn → pn ≤ r → r < 1 →
  (∀ a ∈ Jw, N' • a ∈ J1) → (∀ a ∈ Jw, a ∈ J1 → NLe a r) →
  ∀ a ∈ Jw, ∀ k : ℕ, NLe ((N' * p ^ k) • a) (r ^ k)

def RelationalNormLimitTorsion : Prop := ∀ (P : Type u) [AddCommGroup P] (Γ : Type v)
  [LinearOrderedCommGroupWithZero Γ] (J1 Jw : AddSubgroup P) (NLe : P → Γ → Prop) (p N' e : ℕ)
  (r pn : Γ) (x : P) (xs : ℕ → P), S4NormHyp J1 NLe p pn → pn ≤ r → r < 1 →
  (∀ ε : Γ, ε ≠ 0 → ∃ k : ℕ, r ^ k < ε) →
  (∀ a ∈ Jw, N' • a ∈ J1) → (∀ a ∈ Jw, a ∈ J1 → NLe a r) →
  (∀ k : ℕ, ∀ᶠ i in atTop, ∃ y ∈ Jw, p ^ e • xs i = p ^ k • y) →
  (∀ ε : Γ, ε ≠ 0 → ∀ᶠ i in atTop, ∃ ε' < ε, NLe (x - xs i) ε') →
  (N' * p ^ e) • x = 0

end K
end PadicSections

end
