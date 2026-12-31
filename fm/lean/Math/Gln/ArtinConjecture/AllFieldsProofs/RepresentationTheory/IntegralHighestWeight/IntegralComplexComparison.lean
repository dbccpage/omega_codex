import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.IntegralHighestWeight.CompletionCongruences
import Gln.ArtinConjecture.AllFieldsProofs.PadicGroups.SchwartzFunctions.TotallyComplexStatement
set_option autoImplicit false

theorem ArtinAllFieldsProofs.P3_11.p2LinkH2_holds : ArtinAllFieldsProofs.P3_11.P2LinkH2 := by
  unfold ArtinAllFieldsProofs.P3_11.P2LinkH2
  intro hBW E _ _ N hN p _ Kt _ O _ _ _ ι hι k _ ext hp hext hO W _ _ ρ hρ
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hN)
  exact ArtinAllFieldsLemmas.RationalPolynomialFunctions.main hBW E n p Kt ι hι k ext hp hext hO ρ hρ
