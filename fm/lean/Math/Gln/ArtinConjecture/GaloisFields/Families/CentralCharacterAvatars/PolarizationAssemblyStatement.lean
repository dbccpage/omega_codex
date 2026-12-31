import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.PolarizationStatements
import Gln.ArtinConjecture.GaloisFields.Statements.Families.CentralCharacter
set_option autoImplicit false
namespace ArtinGalois.Fam.F8_pol
def PolarizationOfCentralAvatars : Prop := CenConj → CentralAvatarBaseChange → ∀ [CanP], Up → AutomorphicInputs → FamilyThroughAnchorTheorems → BaseChangeTowerProperties → ArtinGalois.Fam.F8_cen.Frob → FamilyPolarisationStatement
end ArtinGalois.Fam.F8_pol
