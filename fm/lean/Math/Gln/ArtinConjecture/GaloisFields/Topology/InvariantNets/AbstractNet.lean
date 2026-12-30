import Gln.ArtinConjecture.GaloisFields.Topology.InvariantNets.NetConstruction

set_option autoImplicit false

theorem ArtinGalois.TFanR.netAbs_holds : ArtinGalois.TFanR.NetAbs := by
  unfold ArtinGalois.TFanR.NetAbs
  intro E _ _ Z d G _ act hne hcl hZ hsym hdiag htri hcont hinv _ hprop
  exact ArtinGaloisProofs.InvariantSeparatedNet.main Z d act hne hcl hZ hsym hdiag htri hcont hinv hprop
