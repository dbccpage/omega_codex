import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.LocalOperators
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountOperators
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
def LocalHeckeOperatorsOfCount : Prop := CountOps → PadicHeckeComparisonAtPoint → ComplexHeckeComparisonAtPoint → TwistedLocalIntegrality → GelfandKazhdanDuality → (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) →
  ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine → ArtinGalois.CuspidalCohomologyInputs.GenIn → ArtinGalois.CuspidalCohomologyInputs.FlathFactorisationOpenLevel → StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → FormPartLocalHeckeOperator
end ArtinGalois.Fam
