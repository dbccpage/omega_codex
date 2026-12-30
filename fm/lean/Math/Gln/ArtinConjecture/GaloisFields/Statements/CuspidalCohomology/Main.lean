import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.Flath
import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.InvariantSpace
import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.GaloisHeckeAction
import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.PrincipalSeriesPairs
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.ConsequencesOfLocalLanglands
open ArtinGalois.Fam
def P2Fin : Prop := (∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r) → StrongMultiplicityOneHypothesis → ∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D
def GaloisSignOfLocalLanglands : Prop := (∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r) → StrongMultiplicityOneHypothesis → ∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.GaloisSignOnCohomology D
def OrdinaryLineOfLocalLanglands : Prop := (∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r) → StrongMultiplicityOneHypothesis → ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine
def TwoBlockLineOfLocalLanglands : Prop := (∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r) → StrongMultiplicityOneHypothesis → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine
end ArtinGalois.ConsequencesOfLocalLanglands
