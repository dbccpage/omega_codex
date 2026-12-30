import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Rigidity.LengthInduction

set_option autoImplicit false

theorem ArtinGaloisProofs.RigidityModEta.rigJoin_holds : ArtinGaloisProofs.RigidityModEta.RigJoin := by
  unfold ArtinGaloisProofs.RigidityModEta.RigJoin
  intro hF h1 h2 h3
  exact ArtinGaloisProofs.RigidityLengthInduction.continuousRigidityOfSelmerVanishing_of hF h1 h2 h3
