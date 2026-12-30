import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
def OccurrenceOfMuZero : Prop := MuZero → PadicHeckeComparisonAtPoint → ComplexHeckeComparisonAtPoint → (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) →
  StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → OccursInAlgebraicCohomology
def PointCohomologyOfMuZero : Prop := MuZero → PadicHeckeComparisonAtPoint → ComplexHeckeComparisonAtPoint → (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) →
  StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → PtGE
def PtCuspN2 : Prop := MuZero → PadicHeckeComparisonAtPoint → ComplexHeckeComparisonAtPoint → TwistedLocalIntegrality → GelfandKazhdanDuality →
  (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) → ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine → ArtinGalois.CuspidalCohomologyInputs.GenIn →
  ArtinGalois.CuspidalCohomologyInputs.FlathFactorisationOpenLevel → StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → PtCusp
end ArtinGalois.Fam
