import Gln.ArtinConjecture.GaloisFields.PadicGroups.IwasawaShells.ShellSum
import Gln.ArtinConjecture.GaloisFields.PadicGroups.IwasawaShells.ShellsOpen
import Gln.ArtinConjecture.GaloisFields.PadicGroups.IwasawaShells.MultiplicativeHaarMeasure
set_option autoImplicit false

theorem ArtinGalois.ShellSumWhittakerSupport.shP_holds : ArtinGalois.ShellSumWhittakerSupport.ShP := ArtinGaloisProofs.ShellIntegrals.shP

theorem ArtinGalois.ShellSumWhittakerSupport.mulP_holds : ArtinGalois.ShellSumWhittakerSupport.MultiplicativeHaarInCoordinates := by
  unfold ArtinGalois.ShellSumWhittakerSupport.MultiplicativeHaarInCoordinates
  exact fun x D => ⟨fun g _ => ArtinGaloisProofs.ShellIntegrals.lintegral_mul_inv_norm_eq_tsum_shells D g, fun g hg => ArtinGaloisProofs.ShellIntegrals.hasSum_shell_integrals_mul_inv_norm D g hg⟩

theorem ArtinGalois.ShellSumWhittakerSupport.elementaryIdentityOfShellSum_holds : ArtinGalois.ShellSumWhittakerSupport.ElementaryIdentityOfShellSum := by
  unfold ArtinGalois.ShellSumWhittakerSupport.ElementaryIdentityOfShellSum
  exact ArtinGaloisProofs.ShellIntegrals.elementaryIdentityOfEquivariant_of_shP
