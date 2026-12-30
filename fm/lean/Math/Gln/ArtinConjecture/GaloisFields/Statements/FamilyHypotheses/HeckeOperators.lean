import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HeckeLine
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.GaloisOperators
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountGenericTwist
set_option autoImplicit false
namespace ArtinGalois.Fam
def SelectedLineEigencharOfComparison : Prop := ComplexGaloisComparisonAtPoint → GelfandKazhdanDuality → (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) →
  ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine → ArtinGalois.CuspidalCohomologyInputs.GenIn → GenTw → ArtinGalois.Fam.StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → SelectedLineEigencharacter
end ArtinGalois.Fam
