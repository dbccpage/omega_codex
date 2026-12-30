import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.GammaOffZeroStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.Congruence
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical

theorem ArtinAllFieldsProofs.Z.B.headGammaOff0_holds : ArtinAllFieldsProofs.Z.B.HeadGammaOff0 := by
  unfold ArtinAllFieldsProofs.Z.B.HeadGammaOff0
  intro K _ _ w c c' h
  exact funext fun s => ArtinAllFieldsProofs.Z.G.gammaCongr_holds K w c c' h s

end
