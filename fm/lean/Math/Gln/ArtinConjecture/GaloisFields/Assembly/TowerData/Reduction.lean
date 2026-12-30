import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.Statements
set_option autoImplicit false

theorem ArtinGalois.PAN.abstractEstimatesOfTower_holds : ArtinGalois.PAN.AbstractEstimatesOfTower := by
  unfold ArtinGalois.PAN.AbstractEstimatesOfTower
  intro h k k' L K _ _ _ _ hS hb hH T A₀
  obtain ⟨c, hA, hN⟩ := h k k' L K hS hb hH T A₀
  refine ⟨c, hA, fun N₀ => ?_⟩
  obtain ⟨n, Tw, gc, h1, _, _, _, ω, mass, hW⟩ := hN N₀
  exact ⟨ArtinGalois.PW.world T Tw n gc ω mass, h1, hW⟩
