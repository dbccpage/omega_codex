import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterDensity.ExtensionFromCompact
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterDensity.Approximation
set_option autoImplicit false

theorem ArtinGalois.EN.nDens_holds : ArtinGalois.EN.DensityOfCharacterExtension := by
  unfold ArtinGalois.EN.DensityOfCharacterExtension
  intro hE F _ _ S B ξ hBS hξ
  exact ⟨fun hB C δ hC hδ => ArtinGaloisProofs.e_dens.clause1 S B ξ hB hξ C hC hδ,
    fun hB => ArtinGaloisProofs.e_dens.clause2 hE S B ξ hBS hξ hB⟩
