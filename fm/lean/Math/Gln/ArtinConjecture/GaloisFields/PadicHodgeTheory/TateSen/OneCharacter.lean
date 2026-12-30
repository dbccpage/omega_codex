import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.AllPrimes
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.TateSen.TwistWeightsPeriods

set_option autoImplicit false

open ArtinSoluble.P PadicHodge Filter Topology

namespace ArtinGalois.PadicHodgeTateDualityStatements

theorem tateSenSemilinearTwistAllPrimes_holds : ArtinGalois.PadicHodgeTateDualityStatements.TateSenSemilinearTwistAllPrimes := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.TateSenSemilinearTwistAllPrimes ArtinGalois.TateSenFontaineInputs.TateSenSemilinearTwist
  intro q _
  refine ⟨fun H η s hH hη hf => ⟨⟨?_, ?_⟩, fun h0 c hc hcy => ?_⟩, fun H hH c hc hcy => ?_⟩
  · rintro ⟨x, x0, hx⟩
    exact ArtinGaloisProofs.it1.wt_of_inv hH hη x0 hx
  · exact fun h0 => ArtinGaloisProofs.it1.inv_of_wt hH hη (ArtinGaloisProofs.it1.tw_Tw hη hf) h0
  · exact ArtinGaloisProofs.it1.h1_zero hH hη (ArtinGaloisProofs.it1.tw_Tw hη hf) h0 hcy hc
  · exact ArtinGaloisProofs.it1.h1_log hH (fun a ha b hb => by rw [hcy a ha b hb, one_mul]) hc

end ArtinGalois.PadicHodgeTateDualityStatements
