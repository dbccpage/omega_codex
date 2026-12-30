import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.InertiaCorrespondence

noncomputable section

namespace PadicSections
namespace G

def ExponentCongruenceModOrder : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∃ D : ℕ, 0 < D ∧ ∃ N : ℕ, ∀ r : ℕ, r.Prime → N < r →
      ∀ n : ℕ+, (n : ℕ) = orderOf (p : ZMod r) → (D : ZMod n) * (a.1 n - 1) = 0

def ExponentEqOneOfCongruence : Prop :=
  ∀ p : ℕ, 2 ≤ p → ∀ a : ProfiniteInteger, (∃ D : ℕ, 0 < D ∧ ∃ N : ℕ, ∀ r : ℕ, r.Prime → N < r →
      ∀ n : ℕ+, (n : ℕ) = orderOf (p : ZMod r) → (D : ZMod n) * (a.1 n - 1) = 0) →
    ∀ n : ℕ+, a.1 n = 1

theorem galoisHomExponentEqOne_of_congruence (hG : ExponentCongruenceModOrder) (hA : ExponentEqOneOfCongruence) : GaloisHomExponentEqOne := by
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin
  exact hA p (Fact.out : p.Prime).two_le a (hG hC hN hH h0 p l hl hpl F K' hK th a hin)

end G
end PadicSections
