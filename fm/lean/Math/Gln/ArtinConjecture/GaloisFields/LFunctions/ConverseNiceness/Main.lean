import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalStatements.ConverseTheoremNiceness
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseNiceness.FactorComparison
set_option autoImplicit false

theorem ArtinGalois.ConditionalReductions.nNiceK_holds : ArtinGalois.ConditionalReductions.NNiceK := by
  unfold ArtinGalois.ConditionalReductions.NNiceK
  intro hT hE hP
  exact ArtinGaloisProofs.ConverseTheoremNiceness.assemble hT ArtinGaloisProofs.ConverseTheoremNiceness.localFactorComparison_holds₂ hE hP
