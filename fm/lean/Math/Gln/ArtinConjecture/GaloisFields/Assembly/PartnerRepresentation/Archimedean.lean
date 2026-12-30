import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModel.PartnerBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InfinitesimalCharacter.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.SatakeParameters
set_option autoImplicit false
open Filter

theorem ArtinGalois.J6.partnerArch_holds : ArtinGalois.J6.PartnerArch := by
  unfold ArtinGalois.J6.PartnerArch
  refine ⟨?_, fun k _ n φ _ hc hs ψ hψ hne => ?_⟩
  · unfold ArtinGalois.TopN2.InfPar'
    intro F _ _ n φ hc hs
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ArtinGaloisProofs.InfinitesimalCharacterParameters.zero_case F φ hc hs
    · exact ArtinGaloisProofs.InfinitesimalCharacterParameters.pos_case F n hn φ hc hs
  · obtain ⟨g0, h0⟩ := Function.ne_iff.1 hc.ne
    exact ⟨(ArtinGaloisProofs.F8B_cen.cen_main hc hs hψ hne).1.1, (ArtinGaloisProofs.F8B_cen.good_of_mem hc hs h0 hψ).sat⟩
