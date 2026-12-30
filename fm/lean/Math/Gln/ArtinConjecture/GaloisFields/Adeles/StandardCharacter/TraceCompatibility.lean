import Gln.ArtinConjecture.GaloisFields.Adeles.StandardCharacter.LocalComponents
set_option autoImplicit false
open NumberField
noncomputable section

theorem ArtinGalois.StandardCharacterTrace.stdTr_holds : ArtinGalois.StandardCharacterTrace.StdTr := by
  unfold ArtinGalois.StandardCharacterTrace.StdTr
  intro F K _ _ _ _ _ D D' hD hD' v w e hw he b
  subst hw
  rw [ArtinGaloisProofs.StandardCharacterTrace₂.main D D' hD hD' w b, ArtinGaloisProofs.StandardCharacterTrace₂.e_tr (w.under (𝓞 F)) ⟨w, rfl⟩ e he b]
  rfl
