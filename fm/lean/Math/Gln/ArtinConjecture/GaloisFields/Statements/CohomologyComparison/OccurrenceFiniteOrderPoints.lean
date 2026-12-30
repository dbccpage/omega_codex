import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.NaturalityAndBaseChange
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountFiniteOrderCharacters
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam
def OccurrenceOfFinOrderPointOperators : Prop := OpsPMF2 → ArtinGalois.CuspidalCohomologyInputs.CoefficientModuleIsAlgebraic → PadicHeckeComparisonAtPoint → ComplexHeckeComparisonAtPoint → OccursInAlgebraicCohomology
def PointCohomologyOfFinOrderPointOperators : Prop := OpsPMF2 → ArtinGalois.CuspidalCohomologyInputs.CoefficientModuleIsAlgebraic → PointCohomologyOfMuZero
def PtCuspN5 : Prop := DegTr → CenNorm → OpsPMF2 → ArtinGalois.CuspidalCohomologyInputs.CoefficientModuleIsAlgebraic → PtCuspN2
def SignComparisonOfFinOrderPointOperators : Prop := OpsIn2 → OpsPMF2 → MuZero → PadicGaloisComparisonAtPoint → ComplexGaloisComparisonAtPoint → TwistedLocalIntegrality → GelfandKazhdanDuality →
  (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) → ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine → ArtinGalois.CuspidalCohomologyInputs.GenIn →
  ArtinGalois.CuspidalCohomologyInputs.FlathFactorisationOpenLevel → StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → GalStabIn → SgnCmp
def SgnCmpN7 : Prop := ComplexGaloisHeckeProperty → ComplexGaloisSubgroupProperty → ComplexGaloisMulProperty → H0_form → ComplexIsobaricProperty → FormDim → ArtinGalois.CuspidalCohomologyInputs.CoefficientModuleIsAlgebraic → RegularAlgebraicVectorSameSatake → DegDec → CountOps →
  AdUniqEx → PermUniqEx → GalKInv → SignComparisonOfFinOrderPointOperators
end ArtinGalois.Fam
