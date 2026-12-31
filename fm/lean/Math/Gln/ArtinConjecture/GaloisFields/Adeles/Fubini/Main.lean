import Gln.ArtinConjecture.GaloisFields.Adeles.Fubini.ProductMeasure
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.Wl.adelicFubiniClaim_holds : ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubiniClaim := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubiniClaim ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini
  intro K _ _ ι _ _ _ _ _ _ _ μ μi μw hμ hi hw
  exact ArtinGaloisProofs.AdelicFubiniFiniteComponents.main μ μi μw hμ hi hw
