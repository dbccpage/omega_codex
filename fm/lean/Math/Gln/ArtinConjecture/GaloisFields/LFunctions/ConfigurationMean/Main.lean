import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMean.SingleConfiguration
set_option autoImplicit false

theorem ArtinGalois.BadPairingLineShift.dAsm_holds : ArtinGalois.BadPairingLineShift.ConfigBoundOfTwoBlockShift := by
  intro hD hJ hFR hT hM _hE71 _hExch _hZ
  exact ArtinGaloisProofs.NonemptyConfigurationTerms.of_cfg hM (ArtinGaloisProofs.NonemptyConfigurationTerms.cfg_of hT hFR hD hJ)
