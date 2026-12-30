import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.GaloisStableLevels
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.ClosedForms
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.SamePlaceCommutation
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.NebentypusCharacters
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.UniformiserCommutation
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperators
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperatorsLargeLevel
set_option autoImplicit false
namespace ArtinGalois.Fam
def OpsIn2 : Prop := (∀ B : Base, LevelSubgroupOpenCompact (B := B)) ∧ (∀ B : Base, LevelHasTorsionFreeFactor (B := B)) ∧ LevelActionOnCoefficientsExistsAllBases ∧ SphericalHeckeOperatorsExistAllBases ∧ UpOperatorsExistAllBases ∧ HeckeAlgebraOperatorsExistAllBases ∧ PositiveOperatorsExistAllBases ∧
  GaloisActsAtLargeLevel ∧ (∀ B : Base, OperatorsAtDistinctPlacesCommute (B := B)) ∧ SphericalHeckeOperatorsCommute ∧ PositiveOperatorsCommute ∧ UpOperatorsCommuteForUniformisers ∧ (∀ B : Base, Lem5 (B := B))
def CmpInN2 : Prop := OpsIn2 → GalStabIn → ArtinGalois.ParahoricJacquetModule.InvertiblePartIsoJacquet → CmpIn
def CountInN2 : Prop := OpsIn2 → GalStabIn → (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D) →
  (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) → ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine →
  ArtinGalois.CuspidalCohomologyInputs.GenIn → ArtinGalois.CuspidalCohomologyInputs.FlathFactorisationOpenLevel → (∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r) → StrongMultiplicityOneHypothesis → CountIn
def SpecIndepN3 : Prop := OpsIn2 → (∀ B : Base, DescendedLatticeFreeSpanning (B := B)) → IwasawaCompleteForOpenIdeals → OpenFin → GalStabIn → UOperatorUniformizerChange → RnComm → RkBd →
  SpecIndepS
def DirectSummandOfStableLevels : Prop := OpsIn2 → GalStabIn → ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → LevelZeroDirectSummand
end ArtinGalois.Fam
