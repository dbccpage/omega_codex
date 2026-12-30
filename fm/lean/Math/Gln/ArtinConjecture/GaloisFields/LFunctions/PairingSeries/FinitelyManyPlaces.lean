import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.TransferShift
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairingSeries.MeromorphicOrder
set_option autoImplicit false
open NumberField Complex

theorem ArtinGalois.PW.pairingFinitelyManyPlaces_holds : ArtinGalois.PW.BrT := by
  unfold ArtinGalois.PW.BrT
  intro F _ _ a a' b b' ϑ hϑ ha ha' hb hb' hc hc' h h'
  exact ⟨fun ⟨G, hG⟩ => ⟨_, ArtinGaloisProofs.brT.cont_mul hϑ ha ha' hb hb' hc hc' h h' G hG⟩,
    fun G G' hG hG' t => ArtinGaloisProofs.brT.order_eq hϑ ha ha' hb hb' hc hc' h h' G G' hG hG' t⟩
