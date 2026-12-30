import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.ConjugateDualLocal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.ConjugateDualTransport
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.ConjDualFormExistence.starLocB2_holds : ArtinGalois.AutomorphicHeckeAnalysis.ConjDualFormExistence.StarLocB2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.ConjDualFormExistence.StarLocB2 ArtinGalois.AutomorphicHeckeAnalysis.DualRootsConditional.StarLocB
  intro hex k _ _ π w σ hσ
  exact ArtinGaloisProofs.LocalStarTransfer.main π (hex k π) w σ hσ
