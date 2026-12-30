import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

def CartierInjectiveOnOrbit (q : ℕ) (M : HDiv k F) : Prop :=
  ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C →
    ∀ (i : ℕ) (s : ℤ), (s = 1 ∨ s = -1) → ∀ D : HDiv k F, D - (s * (q : ℤ) ^ i) • M ∈ Prin k F →
      ∀ ω ∈ BoundedPoleForms k F ((q : ℤ) • D), C ω = 0 → ω = 0

variable (q : ℕ)

def OrdinaryClassOneOrbit : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ e : ℕ, 0 < e →
    ∃ (N : ℕ) (M : HDiv k F) (f : F), Odd N ∧ N.Coprime q ∧ M.deg = 0 ∧ f ≠ 0 ∧
      IsDivOf k F f (N • M) ∧ e • M ∉ Prin k F ∧ CartierInjectiveOnOrbit (k := k) q M

def OrdinaryClassOneOrbitVariant : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → 2 * g + 1 < (q : ℤ) →
    ∀ (s l : ℕ), l.Prime → s < l → ¬ l ∣ 2 * q → ∀ H : Fin s → AddSubgroup (PicardZero k F),
      (∀ i, ¬ Pic0Tors k F l ≤ H i) →
    ∃ (N : ℕ) (M : HDiv k F) (f : F) (hM : M ∈ DegreeZeroDivisors k F), N.Coprime (2 * q) ∧ l ∣ N ∧ f ≠ 0 ∧
      IsDivOf k F f (N • M) ∧ (∀ n : ℕ, 0 < n → n < N → n • M ∉ Prin k F) ∧
      (∀ i, (QuotientAddGroup.mk ⟨M, hM⟩ : PicardZero k F) ∉ H i) ∧ CartierInjectiveOnOrbit (k := k) q M

end O
end PadicSections
