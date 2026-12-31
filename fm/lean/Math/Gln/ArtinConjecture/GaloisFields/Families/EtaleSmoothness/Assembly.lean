import Gln.ArtinConjecture.GaloisFields.Families.EtaleSmoothness.Etale
import Gln.ArtinConjecture.GaloisFields.Families.EtaleSmoothness.Smooth
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_l2
open ArtinGalois.ReciprocityTheoremAssembly

theorem n_K_l2_of (hν : NuOpen) (hU : AxisPrimeUnderGenerated) : ArtinGalois.ReciprocityTheoremAssembly.N_K_l2 := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.N_K_l2 ArtinGalois.ReciprocityTheoremAssembly.K_l2 ArtinGalois.ReciprocityTheoremAssembly.AllR
  intro _ hF _ _ hC _ B Δ _ D₀ 𝓦 hW
  exact ⟨et_of hF hW, law_und_of_axisPrimeUnderGenerated hF hC hU hW, law_smooth_of_norm_open hF hν hW⟩

end ArtinGaloisProofs.rk_l2
