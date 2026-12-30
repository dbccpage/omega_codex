import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AuxiliaryCharacters.Existence
import Gln.ArtinConjecture.GaloisFields.NumberFields.PrescribedSplitting.Main
set_option autoImplicit false

theorem ArtinGalois.EN.nChars_holds : ArtinGalois.EN.NChars := by
  unfold ArtinGalois.EN.NChars
  intro hM hB hMk
  exact ArtinGaloisProofs.e_chars.chars_of hM hB hMk ArtinGalois.EL.prescribed_splitting_fields_holds
