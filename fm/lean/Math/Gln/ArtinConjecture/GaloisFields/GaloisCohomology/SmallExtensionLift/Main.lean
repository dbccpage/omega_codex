import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SmallExtensionLift.Existence
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements ArtinGalois.Data

theorem ArtinGalois.AutomorphyLiftingGlobalData.oneLayerAnnihilationReduction_holds : ArtinGalois.AutomorphyLiftingGlobalData.OneLayerAnnihilationReduction := by
  intro hC hL hOE hOK hDC hLU p _ δ s F A _ J hp7 hok hcpl hfin hjj T F₀ V D _ ρl f r hm hpT hTp hF₀ hle hpl hloc hr hu
    hstd
  exact ArtinGaloisProofs.QuadraticCharacterAdjoint.main ⟨hp7, hok, hcpl, hfin, hjj, hm, hpT, hTp, hF₀, hle, hpl, hloc, hr, hu, hstd⟩ hC hL hOE hOK hDC hLU
