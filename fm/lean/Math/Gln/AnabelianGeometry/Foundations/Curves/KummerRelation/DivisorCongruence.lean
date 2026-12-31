import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.TwistedRelationProperties

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

def KummerRelDivisorCongruence : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), p.Prime → p ≠ 2 →
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
    ∀ (k k' : Type) [Field k] [Field k'] [Algebra k (FixedFieldInfDelta H)] [Algebra k' (FixedFieldInfDelta (partner al H))],
      TIsConst H k → TIsConst (partner al H) k' →
      ∀ β : HPlace k (FixedFieldInfDelta H) ≃ HPlace k' (FixedFieldInfDelta (partner al H)),
        (∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace k (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)) →
        ∀ a : ℕ, ∃ u : ℕ, ¬ (l : ℤ) ∣ u ∧
          ∀ f f' (D : HDiv k (FixedFieldInfDelta H)) (D' : HDiv k' (FixedFieldInfDelta (partner al H))),
            PowerKummerRelation al z z' H a u f f' → IsDivOf k (FixedFieldInfDelta H) f D →
            IsDivOf k' (FixedFieldInfDelta (partner al H)) f' D' →
              ∃ N : HDiv k' (FixedFieldInfDelta (partner al H)), D' = divisorEquivOfPlaceEquiv β D + ((l ^ a : ℕ) : ℤ) • N

theorem kummerRel_props_of_divisorCongruence (h : KummerRelDivisorCongruence) : ExistsKummerRelationAnyConstants := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ al z z' be hp hp2 hH hK hA H hHo k k' _ _ _ _
    hk hk' β hβ a
  obtain ⟨u, hu, hd⟩ := h p l ka₁ ka₂ K₁ K₂ al z z' be hp hp2 hH hK hA H hHo k k' hk hk' β hβ a
  exact ⟨u, hu, twistedKummerRelation_properties l al z z' hH hK H hHo a u hu β hd⟩

end G
end PadicSections

end
