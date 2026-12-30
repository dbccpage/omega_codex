import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.ComparisonAndCount
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
set_option autoImplicit false
namespace ArtinGalois.Fam
instance canSpec : CanP := ⟨fun B D c 𝔊 => ∃ (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), C.Spec2 W0 ∧ 𝔊 = C.loci⟩
def CanHypN : Prop := OpsIn2 → GalStabIn → LevelZeroDirectSummand → RkBd → SpecializedCohomologyLowDegrees → FormDim → SpecIndepS →
  (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D) → (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) →
  (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.GaloisSignOnCohomology D) → (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.EigensystemIsIsobaric D) →
  ArtinGalois.ParahoricJacquetModule.InvertiblePartIsoJacquet → ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine → IntegralSymmetricPowerStability → ArtinGalois.CuspidalCohomologyInputs.GenIn → ArtinGalois.CuspidalCohomologyInputs.FlathFactorisationOpenLevel → (∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r) → StrongMultiplicityOneHypothesis →
  @CanHyp canSpec
def CanonExN : Prop := InterpolatingComplexExists → WeylDataExist → @CanonEx canSpec
end ArtinGalois.Fam
