import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.GeometricFrobenius
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.NoMonodromy
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.locFinF_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocFinF := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocFinF
  intro x hΦ m χ V X hV hsV _ hm
  exact ArtinGaloisProofs.locFin.main x hΦ m χ V X hV hsV hm
