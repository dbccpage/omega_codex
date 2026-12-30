import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalPeriods.Assembly
import Gln.ArtinConjecture.GaloisFields.Statements.Periods.LocalFactorizationAssembly
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory

theorem ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini.j2_holds : ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini.J2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini.J2
  intro hW hG hH hP hB hPH hL
  exact ArtinGaloisProofs.WhittakerRightTranslates₂.localPeriodFactorisation_of_productFubini hW hG hH hP hB (ArtinGaloisProofs.WhittakerRightTranslates₂.perInvB_of hPH hL)
