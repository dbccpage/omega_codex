import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.HighestWeight
import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.TorusProjection
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.CuspidalCohomologyInputs
def KTypeInjectiveOfMultiplicityOne : Prop := ArtinGalois.Fam.StrongMultiplicityOneHypothesis → CochainMapInjective
def CochLowA : Prop := ArtinGalois.Fam.StrongMultiplicityOneHypothesis → CochLow
def KTypeSurjectiveStatement : Prop := CochainMapSurjective
def HarmonicSmoothStatement : Prop := HarmonicProjectionSmooth
end ArtinGalois.HarmonicFormComparison
