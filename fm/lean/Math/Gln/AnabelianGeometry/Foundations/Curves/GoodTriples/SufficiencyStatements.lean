import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.CriterionStatement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.Statements
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.ReducedPartStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def GoodPairMoving (p l n : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
    ∀ (D Qa Qb A₁ B₁ : HDiv k F) (S : Finset (HPlace k F)),
      IsReducedPair Qa Qb → NoExactFormTriple p l n Qa Qb D → 0 ≤ A₁ → 0 ≤ B₁ → (∀ V, (A₁ + B₁) V ≤ 1) →
      ∃ Za Zb : HDiv k F, IsReducedPair Za Zb ∧ Zb ≠ 0 ∧
        (∀ V, (Za V ≠ 0 ∨ Zb V ≠ 0) → A₁ V = 0 ∧ B₁ V = 0 ∧ V ∉ S) ∧
        (Za - Zb) - (Qa + B₁ - Qb - A₁) ∈ Prin k F ∧
        NoExactFormTriple p l n (A₁ + Za) (B₁ + Zb) D

def DivisorSubInf {k F : Type} [Field k] [Field F] [Algebra k F] (A B : HDiv k F) : HDiv k F :=
  A - A ⊓ B

def GoodPairPullback : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field k'] [IsAlgClosed k'] [CharP k' p] [Field F'] [Algebra k' F'],
    p.Prime → p ≠ 2 → l.Prime → (l : k) ≠ 0 → (∃ a : ℕ, n = l ^ a) → p < n →
    IsFunField k F → IsFunField k' F' →
    ∀ (β : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F'), TIn p l n β mp →
    ∀ (Ga Gb A B : HDiv k F) (X₁ : WGa k F n) (a b : F), a ≠ 0 → b ≠ 0 →
      IsDivOf k F a (A - Ga) → IsDivOf k F b (B - Gb) →
      0 ≤ A → 0 ≤ B → (∀ V, A V ≤ 1) → (∀ V, B V ≤ 1) →
      ∀ (h : (A - Ga - (B - Gb), (0 : HDiv k F)) ∈ WGa k F n) (Ph : Finset (HPlace k F))
        (D' Za' Zb' : HDiv k' F'),
        (QuotientAddGroup.mk D' : Pic k' F') = mp (X₁ + ⟨_, h⟩) →
        (divisorEquivOfPlaceEquiv β (DivisorSubInf A B) + Za' - (divisorEquivOfPlaceEquiv β (DivisorSubInf B A) + Zb'), D') ∈ WGa k' F' n →
        IsReducedPair Za' Zb' → Zb' ≠ 0 →
        (∀ V, (Za' V ≠ 0 ∨ Zb' V ≠ 0) → divisorEquivOfPlaceEquiv β (DivisorSubInf A B) V = 0 ∧
          divisorEquivOfPlaceEquiv β (DivisorSubInf B A) V = 0 ∧ V ∉ Ph.map β.toEmbedding) →
        NoExactFormTriple p l n (divisorEquivOfPlaceEquiv β (DivisorSubInf A B) + Za') (divisorEquivOfPlaceEquiv β (DivisorSubInf B A) + Zb') D' →
        ¬ NoGoodPairCondition p l n mp Ga Gb A B X₁ Ph

end G
end PadicSections

end
