import Gln.ArtinConjecture.GaloisFields.LFunctions.PairingSeries.Twist
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.TwistNormalisation
set_option autoImplicit false
open scoped Classical
noncomputable section

theorem ArtinGalois.PW.normalisationBoundsOfTwist_holds : ArtinGalois.PW.NormalisationBoundsOfTwist := by
  unfold ArtinGalois.PW.NormalisationBoundsOfTwist ArtinGalois.PW.NormalisationBoundsOfRankinSelberg ArtinGalois.PW.BrN
  intro hTw hL hO _ _ _ _ hM k k' L K _ _ _ _ hS T _
  exact ⟨ArtinGaloisProofs.brN.phi_bd hL T, ArtinGaloisProofs.brN.phi_conv hO T,
    fun π => ArtinGaloisProofs.brN.form_out hO hM π.out.1 π.out.2,
    fun f hf => ArtinGaloisProofs.brN.form_bd hL hO f hf,
    fun f hf => ArtinGaloisProofs.brN.tw_clause T f (hTw k f hf)⟩
