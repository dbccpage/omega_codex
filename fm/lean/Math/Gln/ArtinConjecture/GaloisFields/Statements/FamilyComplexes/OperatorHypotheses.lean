import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.FiniteLevelAndLimit
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModules
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.Commutation
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.HeckeModuleForm
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
set_option autoImplicit false
namespace ArtinGalois.Fam
def OpsIn : Prop := (∀ B : Base, LevelSubgroupOpenCompact (B := B)) ∧ (∀ B : Base, LevelHasTorsionFreeFactor (B := B)) ∧ (∀ B : Base, LevelActionOnCoefficientsExists (B := B)) ∧
  (∀ B : Base, SphericalHeckeOperatorsExist (B := B)) ∧ (∀ B : Base, UpOperatorsExist (B := B)) ∧ (∀ B : Base, HeckeAlgebraOperatorsExist (B := B)) ∧
  (∀ B : Base, PositiveOperatorsExist (B := B)) ∧ (∀ B : Base, GaloisOperatorsExist (B := B)) ∧ (∀ B : Base, OperatorsAtDistinctPlacesCommute (B := B)) ∧ (∀ B : Base, Lem5 (B := B))
def FiniteLevelComplexOfOperators : Prop := OpsIn → ArtinGalois.ParahoricJacquetModule.InvertiblePartIsoJacquet → InterpolatingComplexFiniteLevel
def LimitComplexOverOpenIdeals : Prop := IwasawaCompleteForOpenIdeals → InterpolatingComplexLimit
def ComplexOfFiniteLevelAndLimit : Prop := InterpolatingComplexFiniteLevel → InterpolatingComplexLimit → InterpolatingComplexExists
def DirectSummandOfOperators : Prop := OpsIn → ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → LevelZeroDirectSummand
def LowDegreeCohomologyOfOperators : Prop := OpsIn → ArtinGalois.ParahoricJacquetModule.InvertiblePartIsoJacquet → (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2e D) → ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine →
  ArtinGalois.CuspidalCohomologyInputs.GenIn → ArtinGalois.CuspidalCohomologyInputs.FlathDimensionFormula → (∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r) → StrongMultiplicityOneHypothesis → SpecializedCohomologyLowDegrees
def SpecIndepN : Prop := OpsIn → SpecIndepS
def RankBoundOfSummand : Prop := LevelZeroDirectSummand → SpecializedCohomologyLowDegrees → EigensystemBoundsFinite
end ArtinGalois.Fam
