import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.Hypotheses
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.OpenIdeal
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.OpenIdeals
set_option autoImplicit false
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.galP3_holds : ArtinGalois.Fam.GaloisConjugationOfOperators := by
  unfold ArtinGalois.Fam.GaloisConjugationOfOperators
  intro B D c W0 n 𝔞 h𝔞
  exact ArtinGaloisProofs.GaloisPOperator.core B D c W0 n 𝔞 (ArtinGalois.Fam.openFin_holds B D c n 𝔞 h𝔞).1
