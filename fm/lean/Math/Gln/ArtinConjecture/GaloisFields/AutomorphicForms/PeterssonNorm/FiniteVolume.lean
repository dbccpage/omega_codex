import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.IntegrabilityFiniteVolume
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.Separation
set_option autoImplicit false
open NumberField MeasureTheory
open ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGaloisProofs.PeterssonFiniteVolume₂ ArtinGaloisProofs.MeanTestSpectralIdentity

theorem ArtinGalois.AutomorphicHeckeAnalysis.PiB.finVolB_holds : ArtinGalois.AutomorphicHeckeAnalysis.PiB.FinVolB := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PiB.FinVolB
  intro k _ _ g N
  exact vol_gen (g.Z N) _ fun e he x hx => by rw [← ab_eq e he x]; exact hx
