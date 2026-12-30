import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShellUnfolding.ShellIdentity
set_option autoImplicit false

theorem ArtinGalois.ShellFunctionIntegrals.swapA_holds : ArtinGalois.ShellFunctionIntegrals.ShellFunctionSwap := by
  unfold ArtinGalois.ShellFunctionIntegrals.ShellFunctionSwap
  intro hU hS x n D W f mm Φ s a hC t ht hfin
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hC.1; omega⟩
  exact ArtinGaloisProofs.UnipotentIntegralSwap.main hU hS D W f mm Φ s a hC t ht hfin
