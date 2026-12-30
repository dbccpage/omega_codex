import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.TwistNormalisation
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairingSeries.Comparison
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.PW.bridge102J3_holds : ArtinGalois.PW.Bridge102J3 := by
  unfold ArtinGalois.PW.Bridge102J3
  intro hT hS hA hN tw l o a m c tr d
  unfold ArtinGalois.PW.NormalisationBoundsOfTwist ArtinGalois.PW.NormalisationBoundsOfRankinSelberg at hN
  exact ArtinGalois.PW.bridge102J_holds hT hS hA (hN tw l o a m c tr d)
