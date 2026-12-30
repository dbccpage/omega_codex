import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.Statements
import Gln.AnabelianGeometry.Foundations.Curves.PRankTower.CorrespondingSubgroup

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def GoodIffTorsionCount : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    p.Prime → p ≠ 2 → l.Prime → (l : ka) ≠ 0 → IsFunField ka K →
    ∀ H : Subgroup (Gal ka K l), IsOpenSub H → ∀ a : ℕ, p < l ^ a →
    ∀ (A B D : HDiv (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)) (f : FixedFieldInfDelta H), IsReducedPair A B →
      IsDivOf _ _ f (A - B + ((l ^ a : ℕ) : ℤ) • D) →
      ∀ y : M ka K l, y ^ (l ^ a) = (f : M ka K l) → ∀ gE gE₁ : ℕ,
        valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H y)) l = l ^ (2 * gE) →
        valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H (y ^ l))) l = l ^ (2 * gE₁) →
        (NoExactFormTriple p l (l ^ a) A B D ↔
          valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H y)) p = valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H (y ^ l))) p * p ^ (gE - gE₁))

def PartnerTorsionCountsEqual : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), p.Prime → p ≠ 2 →
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → ∀ r : M ka₂ K₂ l,
      valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H r)) p = valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al (stabIn H r))) p ∧
      valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H r)) l = valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al (stabIn H r))) l

def KummerStepPartner : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), p.Prime → p ≠ 2 →
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → ∀ a u : ℕ, ¬ (l : ℤ) ∣ u →
    ∀ (f : FixedFieldInfDelta H) (f' : FixedFieldInfDelta (partner al H)), PowerKummerRelation al z z' H a u f f' →
    ∀ (y : M ka₂ K₂ l) (y' : M ka₁ K₁ l), y ^ (l ^ a) = (f : M ka₂ K₂ l) →
      y' ^ (l ^ a) = (f' : M ka₁ K₁ l) → ∀ j : ℕ, j ≤ a →
        FixedFieldInfDelta (partner al (stabIn H (y ^ (l ^ j)))) = FixedFieldInfDelta (stabIn (partner al H) (y' ^ (l ^ j)))

def GenusFromTorsionCount : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    p.Prime → l.Prime → (l : ka) ≠ 0 → IsFunField ka K →
    ∀ H : Subgroup (Gal ka K l), IsOpenSub H → ∀ r : M ka K l,
      ∃ g : ℕ, valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H r)) l = l ^ (2 * g)

end G
end PadicSections

end
