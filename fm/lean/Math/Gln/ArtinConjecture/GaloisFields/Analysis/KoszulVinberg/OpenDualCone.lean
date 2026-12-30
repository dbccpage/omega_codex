import Gln.ArtinConjecture.GaloisFields.Analysis.KoszulVinberg.DualConeBound

set_option autoImplicit false

theorem ArtinGalois.TFanR.dualOpen_holds : ArtinGalois.TFanR.DualOpen := by
  unfold ArtinGalois.TFanR.DualOpen
  intro E _ _ _ Ω hΩ
  exact ⟨ArtinGaloisProofs.DualConeOpen.isOpen_openDualCone hΩ, ArtinGaloisProofs.DualConeOpen.openDualCone_nonempty hΩ,
    ArtinGaloisProofs.DualConeOpen.convex_openDualCone Ω, ArtinGaloisProofs.DualConeOpen.smul_mem Ω,
    fun x hx => ArtinGaloisProofs.DualConeOpen.bound hΩ x hx⟩
