import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.TwistExistence
set_option autoImplicit false
open NumberField
noncomputable section

theorem ArtinGalois.Fam.TwistedLimitPoints.twSat_holds : ArtinGalois.Fam.TwistedLimitPoints.TwSat := by
  unfold ArtinGalois.Fam.TwistedLimitPoints.TwSat
  intro _ _ hIns _ _ B D c A φ0 _ K1 K2 _ _ h1 h12 h2 l _ _ η hηo hη2 _ n χ φ _ _ hF hOff
  exact ArtinGaloisProofs.TwistSatakeParameters₂.core A hIns h1 h12 h2 η hηo hη2 n φ
    ⟨hF.1, (let ⟨_, hψ, h0, _⟩ := hF.2.2.2.2.1; ArtinGaloisProofs.TwistSatakeParameters₂.sph_of hψ h0)⟩ hOff
