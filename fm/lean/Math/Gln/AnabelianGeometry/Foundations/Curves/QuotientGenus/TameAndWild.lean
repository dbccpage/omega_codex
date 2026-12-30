import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.Statement

namespace PadicSections
namespace G

open PadicSections.B

def HurwitzPrimeOrderTame : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (g g₀ : ℤ) (r : ℕ),
    IsFunField k F → IsGenus k F g → r.Prime → (r : k) ≠ 0 →
    ∀ (s : ConstantPreservingAut₃ k F) (hs : e2OverK s), (∀ y : F, (e2PowK s r).σ y = y) → (∃ y : F, s.σ y ≠ y) →
      IsFunField k (autFixedField₂ s hs) → IsGenus k (autFixedField₂ s hs) g₀ → (r : ℤ) * (2 * g₀ - 2) ≤ 2 * g - 2

def HurwitzPrimeOrderWild : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (g g₀ : ℤ) (r : ℕ),
    IsFunField k F → IsGenus k F g → r.Prime → (r : k) = 0 →
    ∀ (s : ConstantPreservingAut₃ k F) (hs : e2OverK s), (∀ y : F, (e2PowK s r).σ y = y) → (∃ y : F, s.σ y ≠ y) →
      IsFunField k (autFixedField₂ s hs) → IsGenus k (autFixedField₂ s hs) g₀ → (r : ℤ) * (2 * g₀ - 2) ≤ 2 * g - 2

theorem hurwitzPrimeOrderAut_of_tame_of_wild (ht : HurwitzPrimeOrderTame) (hw : HurwitzPrimeOrderWild) : HurwitzPrimeOrderAut := by
  intro k F _ _ _ _ g g₀ r hff hg hr s hs hsr hne hff0 hg0
  by_cases h : (r : k) = 0
  · exact hw k F g g₀ r hff hg hr h s hs hsr hne hff0 hg0
  · exact ht k F g g₀ r hff hg hr h s hs hsr hne hff0 hg0

end G
end PadicSections
