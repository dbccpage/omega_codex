import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.UnramifiedHeckeOperator
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LocalHeckeOperator
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
def LocalHeckeOperatorsOfComparison : Prop := PadicHeckeComparisonAtPoint → ComplexHeckeComparisonAtPoint → TwistedLocalIntegrality → GelfandKazhdanDuality → (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) →
  ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine → ArtinGalois.CuspidalCohomologyInputs.GenIn → ArtinGalois.CuspidalCohomologyInputs.FlathFactorisationOpenLevel → StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → FormPartLocalHeckeOperator
end ArtinGalois.Fam
