import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Involution
set_option autoImplicit false
theorem ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds : ArtinGalois.BaseChangeLemmaOfInputs.StandardConjugationClaim := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.StandardConjugationClaim ArtinGalois.BaseChangeLemmaOfInputs.ConjStd
  exact fun _ _ _ c hc => ⟨ArtinGaloisProofs.a12_conj.c_invol c hc, ArtinGaloisProofs.a12_conj.c_norm c hc⟩
