import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.UnramifiedPolynomial

set_option autoImplicit false
open ArtinGalois.Fam

theorem ArtinGalois.Fam.changeOfDatumImplication_holds : ArtinGalois.Fam.ChangeOfDatumImplication := by
  unfold ArtinGalois.Fam.ChangeOfDatumImplication
  intro _ hUp hI _ hS _ hFk hdeg _ h91 B D c 𝔊 φ0 𝓕
  exact ⟨fun D' L 𝔊' φ0' 𝓕' f eF eK _ _ hf => ArtinGaloisProofs.F9_two.part1 hUp hS hFk hdeg 𝓕 L 𝓕' f eF eK hf,
    fun w hp hu => ArtinGaloisProofs.F9_two.part2 hUp hI hS hFk hdeg h91 𝓕 w hp hu⟩
