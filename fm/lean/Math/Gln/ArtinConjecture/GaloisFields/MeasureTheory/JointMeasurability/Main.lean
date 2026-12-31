import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.JointMeasurability.MeasurableVersion
set_option autoImplicit false

theorem ArtinGalois.BaseChangeLemmaOfInputs.generalisedEigenfunctionClaim_holds : ArtinGalois.BaseChangeLemmaOfInputs.GeneralisedEigenfunctionClaim := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.GeneralisedEigenfunctionClaim
  intro X G _ _ _ _ _ ν _ μ _ κ hκ
  exact ArtinGaloisProofs.FastAeConvergence.ge1 X G ν μ κ hκ
