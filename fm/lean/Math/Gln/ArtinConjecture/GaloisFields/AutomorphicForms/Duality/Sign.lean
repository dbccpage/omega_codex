import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.SignInCoordinates
set_option autoImplicit false

namespace ArtinGalois.TorusSignCoordinates

open NumberField in
theorem signT0_holds : SignT0 := by
  intro F K _ _ _ _ _ htr hgal N t h1 h2
  funext ι
  have hF : ((starRingEnd ℂ).comp ι).comp (algebraMap F K) = ι.comp (algebraMap F K) := by
    have hr2 : ComplexEmbedding.IsReal (ι.comp (algebraMap F K)) :=
      (InfinitePlace.isReal_mk_iff).mp (htr.isReal (InfinitePlace.mk (ι.comp (algebraMap F K))))
    rw [RingHom.comp_assoc]
    exact hr2
  obtain ⟨γ, hγ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := F) ι ((starRingEnd ℂ).comp ι) hF.symm
  have e1 := h1 ι
  have e2 := h2 γ.symm ι
  rw [← hγ] at e1
  have : t ι = - t ι := e2.symm.trans e1
  funext i
  have := congrFun this i
  simp only [Pi.neg_apply, Pi.zero_apply] at *
  linear_combination this / 2

end ArtinGalois.TorusSignCoordinates
