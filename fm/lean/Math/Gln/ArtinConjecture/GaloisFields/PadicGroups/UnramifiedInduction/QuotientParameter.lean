import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.QuotientParameterTrace
set_option autoImplicit false
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.URep2.uParQ_holds : ArtinGalois.AutomorphicHeckeAnalysis.URep2.PrincipalSeriesQuotientParameter := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.URep2.PrincipalSeriesQuotientParameter
  intro _ k _ _ w N _ e he χ hχ σ hQ
  unfold ArtinGalois.AutomorphicHeckeAnalysis.URep2.IsUnramifiedCharFamily ArtinGalois.AutomorphicHeckeAnalysis.URep2.IsUnramifiedCharWithValue at hχ
  choose c hc hcc using hχ
  have H := fun a ε r (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) => ArtinGaloisProofs.UnramifiedParameter.core a ε r hL e he χ c
    (fun i => (hc i).1) (fun i => (hc i).2) hcc σ hQ
  exact ⟨fun a ε r hL => ⟨(H a ε r hL).1, (H a ε r hL).2.1⟩,
    fun a ε r hL => ⟨(H a ε r hL).2.2.1, (H a ε r hL).2.2.2⟩⟩
