import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.WeightComparison
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.CuspidalCohomologyInputs
open ArtinGalois.Fam
def CuspidalCohomologyHypothesesFlath : Prop := CuspidalCohomologyHypothesesCM ∧ FlathFactorisationOpenLevel
def CuspidalCohomologyOfFlath : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B), P2c D ∧ BottomDegreeDescription D
def GaloisSignOfFlath : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B), GaloisSignOnCohomology D
end ArtinGalois.CuspidalCohomologyInputs
