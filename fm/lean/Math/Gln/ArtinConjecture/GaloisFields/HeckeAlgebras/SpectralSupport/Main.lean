import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.HeckeAdjoint
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.Approximation
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.Density
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.S3.xHk_holds : ArtinGalois.AutomorphicHeckeAnalysis.S3.XHk := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.S3.XHk
  intro _
  exact ⟨ArtinGaloisProofs.SpectralSesquilinearForm.hecke_preserves_sphericalL2, ArtinGaloisProofs.SpectralSesquilinearForm.hecke_adjoint_eq_hecke_inv⟩

theorem ArtinGalois.AutomorphicHeckeAnalysis.S3.j_holds : ArtinGalois.AutomorphicHeckeAnalysis.S3.J := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.S3.J
  intro hL2 hA hC
  exact ArtinGaloisProofs.SpectralSesquilinearForm.cStep3_of hL2 hA hC ArtinGaloisProofs.SpectralSesquilinearForm.dens_holds
