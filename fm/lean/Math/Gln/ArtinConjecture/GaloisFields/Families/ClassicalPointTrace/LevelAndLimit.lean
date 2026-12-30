import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.SummandProperties
set_option autoImplicit false
noncomputable section
open Matrix

theorem ArtinGalois.Fam.F8t_cl.pLvl_holds : ArtinGalois.Fam.F8t_cl.ChainRelationOfCohomologyAction := by
  unfold ArtinGalois.Fam.F8t_cl.ChainRelationOfCohomologyAction
  intro B D c H C m A' _ s' θ e r rD dD f g hS L _ yb yt hyt u z hu h
  obtain ⟨hT, hTc, -, hF, hG, hGF, hFG, -, hGTF⟩ := ArtinGaloisProofs.FiniteLevelHomotopy.facts C m s' θ e r rD dD f g hS yb yt hyt h
  rw [ArtinGaloisProofs.FiniteLevelHomotopy.conv]
  exact ArtinGaloisProofs.FiniteLevelHomotopy.core_lvl _ _ _ _ hT hTc _ _ _ hF hG hGF hFG hGTF u z
    (fun x hx hxe => hu x ⟨LinearMap.mem_ker.mpr hx, hxe⟩)

theorem ArtinGalois.Fam.F8t_cl.pLim_holds : ArtinGalois.Fam.F8t_cl.CohomologyActionOfChainRelation := by
  unfold ArtinGalois.Fam.F8t_cl.CohomologyActionOfChainRelation
  intro B D c H C m A' _ s' θ e r rD dD f g hS L _ yb yt hyt u w hmid h huw x hx
  obtain ⟨hT, hTc, hl, hF, hG, -, hFG, hEE, -⟩ := ArtinGaloisProofs.FiniteLevelHomotopy.facts C m s' θ e r rD dD f g hS yb yt hyt h
  rw [ArtinGaloisProofs.FiniteLevelHomotopy.conv] at huw
  obtain ⟨⟨u0, h0⟩, ⟨u2, h2⟩⟩ := hmid
  exact ArtinGaloisProofs.FiniteLevelHomotopy.core_lim _ _ _ _ hT hTc _ hl _ _ hF hG hFG hEE u (ArtinGaloisProofs.FiniteLevelHomotopy.preserves_cycles_boundaries_of_comm h0 h2) w huw x
    (LinearMap.mem_ker.mp hx.1) hx.2
