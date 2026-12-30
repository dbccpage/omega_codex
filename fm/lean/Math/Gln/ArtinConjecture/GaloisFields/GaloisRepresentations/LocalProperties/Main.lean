import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalProperties.IrreduciblePlace
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalProperties.PotentiallyCrystalline
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalProperties.ConjugateSelfDual
set_option autoImplicit false
open scoped NumberField Classical
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid

theorem ArtinGalois.AutomorphyLiftingGlobalData.localPropertiesOfChebotarev_holds : ArtinGalois.AutomorphyLiftingGlobalData.LocalPropertiesOfChebotarev := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.LocalPropertiesOfChebotarev ArtinGalois.AutomorphyLiftingGlobalData.PiLoc
  intro hcl hAD hRL hBA hSH hch p _ d1 d2 d3 d4
  exact ⟨ArtinGaloisProofs.FormLocalProperties.isRep d4, ArtinGaloisProofs.FormLocalProperties.conjSelfDual₂ hBA hch d4, ArtinGaloisProofs.FormLocalProperties.stepHodgeTateWeights_global hSH d4,
    fun P hP => ArtinGaloisProofs.FormLocalProperties.isPotentiallyCrystallineAt_over_p hAD d4 P hP, ArtinGaloisProofs.FormLocalProperties.z_part hAD hBA d4, ArtinGaloisProofs.FormLocalProperties.part6 hAD hRL d4⟩
