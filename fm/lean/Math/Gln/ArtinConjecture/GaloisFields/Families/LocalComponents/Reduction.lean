import Gln.ArtinConjecture.GaloisFields.Families.LocalComponents.Assembly
import Gln.ArtinConjecture.GaloisFields.Families.LocalComponents.Tempered
import Gln.ArtinConjecture.GaloisFields.Families.LocalComponents.TwistedDual
set_option autoImplicit false
open ArtinGalois.AutomorphicHeckeAnalysis.MemK2
namespace ArtinGaloisProofs.TowerMemberLocalComponents

theorem head_of_key2 (hD : SupercuspidalUnitaryConjugateDual) (hL : FiniteSupercuspidalList) : ArtinGalois.ConditionalImplications.MembershipOfSchurOrthogonality :=
  head_of_key towerComponentsTempered_holds hD kTwDual hL

end ArtinGaloisProofs.TowerMemberLocalComponents
