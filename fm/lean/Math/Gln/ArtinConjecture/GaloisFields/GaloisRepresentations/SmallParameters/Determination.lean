import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.RestrictionToWeilGroup
set_option autoImplicit false
namespace ArtinGalois.E

theorem smallIsoOfTraceEq_holds : SmallIsoOfTraceEq := fun x n U V hU hV h => ArtinGaloisProofs.SmallParameterTraceDetermination.iso_of_tr x n U V hU hV h

end ArtinGalois.E
