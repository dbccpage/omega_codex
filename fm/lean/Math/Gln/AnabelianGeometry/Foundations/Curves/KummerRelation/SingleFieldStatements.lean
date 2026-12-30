import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.TorsionCountAnyConstants
import Gln.AnabelianGeometry.Foundations.Statements.PRank.Cartier
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def CartierInjectivityCriterion : Prop :=
  ∀ (p l a : ℕ) (k F E₁ E : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field E₁] [Algebra k E₁] [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E]
    [Algebra E₁ E] [IsScalarTower k E₁ E], p.Prime → p ≠ 2 → l.Prime → l ≠ p → p < l ^ a →
    IsFunField k F → IsFunField k E₁ → IsFunField k E →
    ∀ c : KummerCyclicCover (k := k) (F := E₁) l E, Algebra.adjoin F {c.f} = ⊤ →
    ∀ f : F, c.f ^ (l ^ (a - 1)) = algebraMap F E₁ f →
    ∀ A B D : HDiv k F, IsReducedPair A B → IsDivOf k F f (A - B + ((l ^ a : ℕ) : ℤ) • D) →
    ∀ CE : KaehlerDifferential k E →+ KaehlerDifferential k E, IsCartier p CE →
      (Set.InjOn CE c.newHolo ↔ NoExactFormTriple p l (l ^ a) A B D)

def CartierInjectiveIffTorsionCount : Prop :=
  ∀ (p l : ℕ) (k E₁ E : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field E₁] [Algebra k E₁]
    [Field E] [Algebra k E] [Algebra E₁ E] [IsScalarTower k E₁ E], p.Prime → l.Prime → l ≠ p →
    IsFunField k E₁ → IsFunField k E → ∀ c : KummerCyclicCover (k := k) (F := E₁) l E,
    ∀ CE : KaehlerDifferential k E →+ KaehlerDifferential k E, IsCartier p CE →
    ∀ gE gE₁ : ℕ, IsGenus k E gE → IsGenus k E₁ gE₁ →
      (Set.InjOn CE c.newHolo ↔
        Nat.card (picTors k E p) = Nat.card (picTors k E₁ p) * p ^ (gE - gE₁))

def KummerStepStabilizerField : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ), l.Prime →
    (l : ka) ≠ 0 → IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
    ∀ (j : ℕ) (y : M ka K l) (h : FixedFieldInfDelta H), y ^ (l ^ j) = (h : M ka K l) →
      (¬ ∃ c : FixedFieldInfDelta H, c ^ l = h) →
      IsOpenSub (stabIn H y) ∧
      FixedFieldInfDelta (stabIn H y) = IntermediateField.adjoin K ((FixedFieldInfDelta H : Set (M ka K l)) ∪ {y}) ∧
      (0 < j → ¬ ∃ c : FixedFieldInfDelta (stabIn H (y ^ l)), (c : M ka K l) ^ l = y ^ l)

def GenusEqOfTorsionCard : Prop :=
  ∀ (p l : ℕ) (k E : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field E] [Algebra k E],
    p.Prime → l.Prime → l ≠ p → IsFunField k E → ∀ g : ℕ,
      Nat.card (picTors k E l) = l ^ (2 * g) → IsGenus k E g

end G
end PadicSections

end
