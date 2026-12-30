import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.MarkedCurve

noncomputable section

namespace PadicSections
namespace G
namespace LR

open B GenusOneLevelSubgroup

def MarkedGenusOneIsomorphismCriterion : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime →
  ∀ (k k' Y Y' : Type) [Field k] [Field k'] [Field Y] [Field Y'] [Algebra k Y] [Algebra k' Y']
    [CharP k p] (A : Type) [AddCommGroup A] (t₀ t₁ t₂ : A) (T : Tri k Y A) (T' : Tri k' Y' A),
    (l : k) ≠ 0 → IsFreeGenusOneAction l t₀ t₁ t₂ T → IsFreeGenusOneAction l t₀ t₁ t₂ T' → (∃ a : A, 2 • a ≠ 0) →
  ∀ si : k ≃+* k', (∀ a, T'.z a = (T.z a).map si) →
  ∃ th : Y ≃+* Y',
    ((∀ c : k, th (algebraMap k Y c) = algebraMap k' Y' (si c)) ∧ th T.y = T'.y ∧
      (∀ x, x ∈ T'.O.1 ↔ th.symm x ∈ T.O.1) ∧ (∀ x, x ∈ T'.Q.1 ↔ th.symm x ∈ T.Q.1) ∧
      ∀ (a : Multiplicative A) (x : Y), th (T.tr a x) = T'.tr a (th x)) ∧
    (∀ x, th (T.io x) = T'.io (th x)) ∧
    ∀ th' : Y ≃+* Y',
      ((∀ c : k, th' (algebraMap k Y c) = algebraMap k' Y' (si c)) ∧ th' T.y = T'.y ∧
        (∀ x, x ∈ T'.O.1 ↔ th'.symm x ∈ T.O.1) ∧ (∀ x, x ∈ T'.Q.1 ↔ th'.symm x ∈ T.Q.1) ∧
        ∀ (a : Multiplicative A) (x : Y), th' (T.tr a x) = T'.tr a (th' x)) → th' = th

end LR
end G
end PadicSections
