import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.Existence
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPoles.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.Main
set_option autoImplicit false

theorem ArtinGalois.EN.nCore_holds : ArtinGalois.EN.NCore := fun hM hB hCh hCI _ _ _ _ _ _ _ hTP hPP B hBs =>
  ArtinGaloisProofs.e_core.core_main hM.orth hM.lrs hB.tw (ArtinGalois.EL.rankOneReduction_holds hM hB.nearPar hB.hk hB.tw) (ArtinGalois.TemperedRankinSelbergFiniteness.nClaim_holds hM hB)
    hB.adj hB.ip hB.dict hCh hCI hTP hPP B hBs
