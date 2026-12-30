import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.ClosedFormReduction
import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.DerivativeDecay
set_option autoImplicit false
open ArtinGalois.Z ArtinGalois.QuotientStokesForms

theorem ArtinGalois.OmegaClosedThetaDecay.thetaDecayOfHolomorphic_holds : ArtinGalois.OmegaClosedThetaDecay.ThetaDecayOfHolomorphic := by
  unfold ArtinGalois.OmegaClosedThetaDecay.ThetaDecayOfHolomorphic
  exact fun h1a h1b hH => ArtinGaloisProofs.z6thd.thD h1a h1b hH

theorem ArtinGalois.OmegaClosedThetaDecay.omegaClosedOfLeibniz_holds : ArtinGalois.OmegaClosedThetaDecay.OmegaClosedOfLeibniz := by
  unfold ArtinGalois.OmegaClosedThetaDecay.OmegaClosedOfLeibniz
  exact fun hD hL => ArtinGaloisProofs.z6thd.omegaClosed_of hD hL
