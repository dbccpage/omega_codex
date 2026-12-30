import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.Defs
set_option autoImplicit false
namespace ArtinGalois.Fam.F12_three
def CoefficientExtensionGeneration : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → ArtinGalois.FA.CharpolyRootsAtPoint → ApiRec → FamilyLevelIndependence → FamilyBaseChangeTheorem → FamilyChangeOfDatum → FamilyAxisTheorem → Kap
def MinimalPolynomialTheorem : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → ArtinGalois.FA.CharpolyRootsAtPoint → ApiRec → FamilyLevelIndependence → FamilyBaseChangeTheorem → FamilyChangeOfDatum → FamilyAxisTheorem → Pol
def SeparationAboveOriginTheorem : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → ArtinGalois.FA.CharpolyRootsAtPoint → ApiRec → FamilyLevelIndependence → FamilyBaseChangeTheorem → FamilyChangeOfDatum → FamilyAxisTheorem → Sep
def SeparatingHeckeElementOfParts : Prop := ∀ [CanP], Kap → Lev → Pol → Sep → Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → FamilyAxisTheorem → FamilyComparisonProposition
end ArtinGalois.Fam.F12_three
