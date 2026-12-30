import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerShellIntegral.ShellIdentity
set_option autoImplicit false

theorem ArtinGalois.ShellFunctionIntegrals.swappedIntegralFubini_holds : ArtinGalois.ShellFunctionIntegrals.SwappedIntegralFubini := by
  unfold ArtinGalois.ShellFunctionIntegrals.SwappedIntegralFubini
  intro x n D W f m Φ s a h hfin
  exact ArtinGaloisProofs.ShellIntegralChangeOfVariables.main h s a hfin
