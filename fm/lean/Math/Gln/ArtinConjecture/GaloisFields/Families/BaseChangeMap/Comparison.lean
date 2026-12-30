import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.FamilyThroughPoint
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.ShiftedDatumTransfer.qCmp_holds : ArtinGalois.Fam.ShiftedDatumTransfer.FamilyAtLargerSetComparison := by
  unfold ArtinGalois.Fam.ShiftedDatumTransfer.FamilyAtLargerSetComparison
  intro _ hyp
  obtain ⟨hUp, hI, -, hS, -, hAF, -, -, -, -, h91, h92, -⟩ := hyp
  unfold ArtinGalois.Fam.ForallCyclicExtensionSetting
  intro B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 _ _ _ _ _ _ g Q _ _ _ _ S h hq _ _ χ' x' φ' hA hx _ hO
    S'' h'' σ hσ hle hq'' hev hOK hU 𝔊'' hcan 𝓕'' hμ
  exact ArtinGaloisProofs.ShiftedDatumComparison.core hUp hI hS hAF h91 h92 𝓕' χ' x' φ' hA hx hO S'' h'' σ hσ hle hq'' hev hOK hU 𝔊'' hcan 𝓕'' hμ
