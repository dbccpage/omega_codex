import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.DeterminantPowerProof
set_option autoImplicit false

theorem ArtinAllFieldsProofs.P3_11.galoisCharFiniteOrder_holds : ArtinAllFieldsProofs.P3_11.GaloisCharFiniteOrder := by
  unfold ArtinAllFieldsProofs.P3_11.GaloisCharFiniteOrder
  intro p _ K _ N r hr hirr a ψ hψ hE
  exact ArtinAllFieldsLemmas.CharacterPowerDeterminant.main p K N r hr hirr a ψ hψ hE
