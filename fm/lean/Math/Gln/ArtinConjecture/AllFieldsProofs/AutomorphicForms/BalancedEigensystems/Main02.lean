import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.Statements
set_option autoImplicit false

theorem ArtinAllFieldsProofs.P3_11.balancedTopOfTrivialFlag_holds : ArtinAllFieldsProofs.P3_11.BalancedTopOfTrivialFlag := by
  unfold ArtinAllFieldsProofs.P3_11.BalancedTopOfTrivialFlag ArtinAllFieldsProofs.P3_11.BalancedTopDegree
  intro h0 hT E _ _ N hN hP
  exact ⟨h0 E N hN hP, hT E N hN hP⟩
