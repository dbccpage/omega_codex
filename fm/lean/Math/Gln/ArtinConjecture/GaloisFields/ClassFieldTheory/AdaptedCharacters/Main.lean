import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AdaptedCharacters.Construction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.Main
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false

theorem ArtinGalois.EN.nAdapt_holds : ArtinGalois.EN.NAdapt := fun hD hM hB =>
  ArtinGaloisProofs.e_adapt.adapt_of hD hM hB (ArtinGalois.EL.rankOneReduction_holds hM hB.nearPar hB.hk hB.tw)
