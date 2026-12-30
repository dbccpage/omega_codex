import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.PositiveWeight
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterSumConnection.SameBreaks

set_option autoImplicit false

namespace ArtinGalois.BNodes4

theorem characterSumsConnectedOfBreaks_holds : ArtinGalois.BNodes4.CharacterSumsConnectedOfBreaks := by
  intro hB p _ k P b κ χ χ' hκ hAt pc pc' hs hs' hsb
  exact ArtinGaloisProofs.ConnectingCharacterSums.main hB hκ hAt pc pc' hs hs' hsb

end ArtinGalois.BNodes4
