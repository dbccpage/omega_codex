import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.ExactConstantsStatements
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.TorsionCountStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def GoodIffTorsionCountAnyConstants : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    p.Prime → p ≠ 2 → l.Prime → (l : ka) ≠ 0 → IsFunField ka K →
    ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
    ∀ (k : Type) [Field k] [Algebra k (FixedFieldInfDelta H)], TIsConst H k → ∀ a : ℕ, p < l ^ a →
    ∀ (A B D : HDiv k (FixedFieldInfDelta H)) (f : FixedFieldInfDelta H), IsReducedPair A B →
      IsDivOf _ _ f (A - B + ((l ^ a : ℕ) : ℤ) • D) →
      ∀ y : M ka K l, y ^ (l ^ a) = (f : M ka K l) → ∀ gE gE₁ : ℕ,
        valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H y)) l = l ^ (2 * gE) →
        valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H (y ^ l))) l = l ^ (2 * gE₁) →
        (NoExactFormTriple p l (l ^ a) A B D ↔
          valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H y)) p = valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H (y ^ l))) p * p ^ (gE - gE₁))

end G
end PadicSections

end
