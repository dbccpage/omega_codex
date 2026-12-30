import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.TopFieldSteps
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeData.AlmostEverywhere
set_option autoImplicit false
open NumberField
noncomputable section

theorem ArtinGalois.TopFieldSteps.datB_holds : ArtinGalois.TopFieldSteps.WeakBaseChangeSatakeData := by
  unfold ArtinGalois.TopFieldSteps.WeakBaseChangeSatakeData
  intro hT k _ _ Tw e t ht E E' _ _ hE h
  have hn : ∀ v, ∀ z ∈ t v, ‖z‖ = 1 := hT k Tw e t ht
  refine ⟨fun A B hA hB hbA hae => ArtinGaloisProofs.datB.weakBaseChange_of_ae hE h t hn hA.1 hB hbA hae,
    fun A B hA hB hbA hbB => ArtinGaloisProofs.datB.ae_baseChange_of_weakBaseChange_tower hE h t hA.1 hB.1 hbA hbB, fun hw => ?_,
    fun A _ hbA => ArtinGaloisProofs.datB.isSum_of_weakBaseChange hE t hn hbA⟩
  obtain ⟨B, hB⟩ := hw
  have hbc : ArtinGalois.EntirenessBoundedConductor.IsBC hE t B := hB
  exact ⟨B, ArtinGaloisProofs.datB.isSum_of_weakBaseChange hE t hn hbc, hbc⟩
