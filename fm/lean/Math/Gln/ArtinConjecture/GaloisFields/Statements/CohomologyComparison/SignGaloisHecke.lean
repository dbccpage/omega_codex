import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.NaturalModelGalois
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.ComplexHypotheses
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam
def SgnCmpN6 : Prop := ComplexGaloisHeckeProperty → ComplexGaloisSubgroupProperty → ComplexGaloisMulProperty → H0_form → ComplexIsobaricProperty → SgnCmpN5
end ArtinGalois.Fam
