import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisChainMap.Augmentation
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical

namespace ArtinGalois.HarmonicFormComparison

theorem chainG_holds : ArtinGalois.HarmonicFormComparison.ChainG := by
  unfold ArtinGalois.HarmonicFormComparison.ChainG
  intro B D j wt V _ _ σ ρi _ hext U Uw S _ g α Ah J ψ hdat gK a hA
  exact ⟨fun k ω hω => ArtinGaloisProofs.GaloisConjugateCochains.galoisTransport_mem_forms j hext hdat hA k ω hω,
    fun d hd k ω h => ArtinGaloisProofs.GaloisConjugateCochains.galoisTransport_differential j hext hdat hA d hd k ω h,
    fun k γ ω => ArtinGaloisProofs.GaloisConjugateCochains.galoisTransport_leftTranslate hdat hA k γ ω,
    fun aug haug f => ArtinGaloisProofs.GaloisConjugateCochains.galoisTransport_augmentation j hext hdat hA aug haug f⟩

end ArtinGalois.HarmonicFormComparison
