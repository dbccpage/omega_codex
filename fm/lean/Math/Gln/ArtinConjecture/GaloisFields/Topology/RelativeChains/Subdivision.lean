import Gln.ArtinConjecture.GaloisFields.Topology.RelativeChains.SubdivisionHomotopy
set_option autoImplicit false

theorem ArtinGalois.SmallRelativeCycleSubdivision.subdivision_holds : ArtinGalois.SmallRelativeCycleSubdivision.FineSubdivisionExists := by
  intro K _ _ N X e U D B hU hD hB hb
  exact ArtinGaloisProofs.v6_sub.main X U hU _ _ e D B hD hB hb
