import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.ToralSupport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.TorusSupport.ParameterOfSupport
open BaseChangeAndInduction (Chr ch)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

theorem ArtinGalois.Fam.suppTor_holds : ArtinGalois.Fam.SuppTor := by
  unfold ArtinGalois.Fam.SuppTor
  intro k _ n φ π hn _ hl v a ε r hL
  refine ⟨fun V hV U hU => ?_, fun μ hc hb hs V hV => ?_⟩
  · obtain ⟨τ, hτ, hVi⟩ := hV
    obtain ⟨μ, hc, hsc, hsupp⟩ := ArtinGaloisProofs.TorusCuspidalSupport.fwd hL τ V hVi U hU
    exact ⟨μ, hc, hsc, by rw [← ArtinGaloisProofs.l3b.loc_cl hn π hl hτ]; exact hsupp⟩
  · obtain ⟨τ, hτ, hVi⟩ := hV
    obtain ⟨U, hU, hsc⟩ := ArtinGaloisProofs.TorusCuspidalSupport.conv hL hn τ μ hc hb (by rw [ArtinGaloisProofs.l3b.loc_cl hn π hl hτ]; exact hs)
    exact ⟨U, ArtinGaloisProofs.l3b.isSum_of_iso₂ hU hVi, hsc⟩
