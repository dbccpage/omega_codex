import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part04

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

def PicTorsionTransferRootsOfUnity : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂] [Finite ka₂]
    [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z'), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → IsPrimitiveRootSystem l z → IsPrimitiveRootSystem l z' →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
    ∀ (f : FixedFieldInfDelta H) (f' : FixedFieldInfDelta (partner al H)), PrimePowerKummerRelation al z z' (H ⊓ Delta ka₂ K₂ l) 1 f f' →
      ∀ r : M ka₂ K₂ l, r ^ l = (f : M ka₂ K₂ l) →
      valuationPicZeroTorsionCard (FixedFieldInfDelta H) l = valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al H)) l →
      valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H r)) l = valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al (stabIn H r))) l →
      valuationPicZeroTorsionCard (FixedFieldInfDelta H) 2 = valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al H)) 2 →
      valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H r)) 2 = valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al (stabIn H r))) 2 →
      ∀ (t : FixedFieldInfDelta H) (BB Df : HDiv (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)) (t' : FixedFieldInfDelta (partner al H))
        (BB' Df' : HDiv (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H))),
        FormDivIs (dd (k := towerFieldConstants (FixedFieldInfDelta H)) t) (2 • BB) → IsDivOf _ _ f Df →
        FormDivIs (dd (k := towerFieldConstants (FixedFieldInfDelta (partner al H))) t') (2 • BB') → IsDivOf _ _ f' Df' →
        (∃ V, ¬ (l : ℤ) ∣ Df V) → (Ord l BB Df ↔ Ord l BB' Df')

end G
end PadicSections
