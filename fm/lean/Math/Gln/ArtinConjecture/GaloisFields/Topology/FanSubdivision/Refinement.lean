import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.Statements
import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.GeneratorLists

set_option autoImplicit false

theorem ArtinGalois.TFan.refine_holds : ArtinGalois.TFan.Refine := by
  unfold ArtinGalois.TFan.Refine
  intro E _ _ _ Ω G _ act F 𝒱 hΩ _ hF iF hV
  exact ArtinGaloisProofs.FanDerivedSubdivision.main act F 𝒱 hΩ hF iF hV
