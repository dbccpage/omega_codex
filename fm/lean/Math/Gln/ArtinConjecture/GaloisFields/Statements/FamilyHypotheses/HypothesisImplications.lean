import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.ComplexHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountOperators
set_option autoImplicit false
namespace ArtinGalois.Fam
def LiftIn : Prop := OpsIn2 ∧ GalStabIn ∧ IwasawaCompleteForOpenIdeals ∧ OpenFin
def GaloisHeckeOfLift : Prop := LiftIn → ComplexGaloisHeckeProperty
def H0_hmul_N : Prop := LiftIn → H0_hmul
def HeckeOneOfLift : Prop := LiftIn → ComplexHeckeOneProperty
def GaloisSubgroupOfLift : Prop := LiftIn → ComplexGaloisSubgroupProperty
def GaloisMulOfLift : Prop := LiftIn → ComplexGaloisMulProperty
def H0_form_N : Prop := LiftIn → SpecializedCohomologyLowDegrees → CmpIn → (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D) →
  (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) → H0_form
def H0_sign_N : Prop := LiftIn → SpecializedCohomologyLowDegrees → CmpIn → (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.GaloisSignOnCohomology D) → H0_sign
def LevelZeroPropertyOfLift : Prop := LiftIn → LevelZeroDirectSummand → ComplexLevelZeroProperty
def OldformPropertyOfLift : Prop := LiftIn → SpecializedCohomologyLowDegrees → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine → ComplexOldformProperty
def IsobaricPropertyOfLift : Prop := LiftIn → SpecializedCohomologyLowDegrees → (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.EigensystemIsIsobaric D) → ComplexIsobaricProperty
def LevelZeroIsobaricOfLift : Prop := LiftIn → SpecializedCohomologyLowDegrees → LevelZeroDirectSummand → (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.EigensystemIsIsobaric D) → ComplexLevelZeroIsobaricProperty
def H0_bern_N : Prop := LiftIn → H0_bern
def BernsteinPropertyOfLift : Prop := LiftIn → ComplexBernsteinProperty
def H0_toral_N : Prop := LiftIn → SpecializedCohomologyLowDegrees → H0_toral
def AuxPlaceOperatorOfLift : Prop := LiftIn → SpecializedCohomologyLowDegrees → ArtinGalois.ParahoricJacquetModule.InvertiblePartIsoJacquet → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine → ComplexAuxPlaceOperatorProperty
def H9_iso_N : Prop := LiftIn → (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.EigensystemIsIsobaric D) → IntegralSymmetricPowerStability → H9_iso
def H9_tr_N : Prop := LiftIn → SpecializedCohomologyLowDegrees → H9_tr
end ArtinGalois.Fam
