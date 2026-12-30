import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateComponents.InvariantSums
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section

theorem ArtinGalois.AbelianExtensionCharacters.nConj_holds : ArtinGalois.AbelianExtensionCharacters.GaloisInvarianceReduction := by
  unfold ArtinGalois.AbelianExtensionCharacters.GaloisInvarianceReduction ArtinGalois.AbelianExtensionCharacters.Conj ArtinGalois.Par.AllL ArtinGalois.Pair.AllExt
  intro hM hB hO _hI hR hA a ε r hL F K _ _ _ _ _ hG v w w' e e' he he' m Z Y Y' hY hY'
  exact ⟨fun n V T T' hT hT' => ArtinGaloisProofs.e_conj.clause1 hM.llc hG e e' he he' hY hY' hT hT',
    fun A' a0 X hS hAE hX => ArtinGaloisProofs.e_conj.clause2 ⟨hM, hB, hO, hL⟩ hR hA hG e e' he he' hY hY' A' a0 X hS hAE hX⟩
