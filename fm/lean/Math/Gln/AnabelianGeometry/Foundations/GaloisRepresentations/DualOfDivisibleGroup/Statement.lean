import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.Defs

noncomputable section

namespace PadicSections
namespace G

def DivisiblePrimaryStructureCard : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (J : Type) [AddCommGroup J],
    (∀ x : J, ∃ c : ℕ, (l ^ c) • x = 0) → (∀ x : J, ∃ y : J, l • y = x) →
    {x : J | l • x = 0}.Finite → ∃ r : ℕ, Nat.card {x : J | l • x = 0} = l ^ r ∧
      Nonempty (J ≃+ (Fin r → PadicQuotientInt l))

def PruferDualPrecomp (l : ℕ) [Fact l.Prime] {J : Type} [AddCommGroup J] (B : J →+ J) :
    (J →+ PadicQuotientInt l) →ₗ[ℤ_[l]] (J →+ PadicQuotientInt l) where
  toFun φ := φ.comp B
  map_add' φ ψ := by ext x; simp
  map_smul' a φ := by ext x; simp

def PruferDualTraceReduction : Prop :=
  DivisiblePrimaryStructureCard → PruferEndEqSmul →
  ∀ (l : ℕ) [Fact l.Prime] (J : Type) [AddCommGroup J],
    (∀ x : J, ∃ c : ℕ, (l ^ c) • x = 0) → (∀ x : J, ∃ y : J, l • y = x) →
    {x : J | l • x = 0}.Finite →
    ∀ (B : J →+ J) (c : ℕ) (Mc : Type) [AddCommGroup Mc] [Module (ZMod (l ^ c)) Mc]
      (e : Mc ≃+ NsmulTorsion J (l ^ c)) (T : Mc →ₗ[ZMod (l ^ c)] Mc),
      (∀ x : Mc, ((e (T x) : NsmulTorsion J (l ^ c)) : J) = B (e x : J)) →
      PadicInt.toZModPow c (LinearMap.trace ℤ_[l] (J →+ PadicQuotientInt l) (PruferDualPrecomp l B)) =
        LinearMap.trace (ZMod (l ^ c)) Mc T

end G
end PadicSections
