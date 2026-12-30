import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ParameterInduction
set_option autoImplicit false
namespace ArtinGalois.RCt
theorem ParDOf_holds : ParDOf := fun hW hP hT => ArtinGaloisProofs.ParameterInduction.parDAll_of hW hP hT
end ArtinGalois.RCt
