import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.HeckeModuleForm
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WignerLemma
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.CuspidalCohomologyInputs
open ArtinGalois.Fam
def CuspidalCohomologyHypotheses : Prop := ArtinGalois.RCt.A2o ∧ ArtinGalois.RCt.FrN ∧ ArtinGalois.RCt.ParDAll ∧ L1b ∧ ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatumExists₂ ∧ ArtinGalois.ArchimedeanStandardDatum.CohomologyStatementTotallyComplex ∧ ArtinGalois.ArchimedeanStandardDatum.ArchimedeanStatementTotallyComplex ∧
  ArtinGalois.ArchimedeanStandardDatum.WignerLemmaHarmonicForms ∧ ArtinGalois.ArchimedeanStandardDatum.NoncuspidalHarmonicEigenformStatement
def P2b : Prop := CuspidalCohomologyHypotheses → ∀ {B : Base} (D : Datum B), P2c D ∧ P2e D
def GaloisSignOfHarmonicCochains : Prop := CuspidalCohomologyHypotheses → ∀ {B : Base} (D : Datum B), GaloisSignOnCohomology D
end ArtinGalois.CuspidalCohomologyInputs
