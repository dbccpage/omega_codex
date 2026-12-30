import Gln.ArtinConjecture.GaloisFields.Families.ZetaFamilies.Defs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.Statement
set_option autoImplicit false
namespace ArtinGalois.Fam
def ZetaFamiliesTheoremOfInputs : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → UltrapowerFamilyRingProperties → AxisWeightMapUnique → AxisCharacterTheorem → TwistedFormsAreAnchors → SliceCompleteLocal →
  DescentsExistUnique.WtPsi → CuspidalInduction.PHk → ZetaFamiliesTheorem
end ArtinGalois.Fam
