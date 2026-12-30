import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.GeneratorAction
import Gln.ArtinConjecture.GaloisFields.Families.CyclicAction.Main02
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.PlaceTranslation
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.GammaCoordinates
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.FamilyDescent
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_l5
open ArtinGalois.ReciprocityTheoremAssembly

section
variable [ArtinGalois.Fam.CanP]

theorem cyclicDescent_of_etale_of_descent (het : EtaleHypothesis) (hd : Desc) : ArtinGalois.ReciprocityTheoremAssembly.K_l5 := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.K_l5 ArtinGalois.ReciprocityTheoremAssembly.AllR
  intro hF hS hE hC hB B Δ hR D₀ 𝓦 hW henl i' i h n C hcut hspl hunr τ hτ k₀
  have hP : Pre 𝓦 i' n C τ := ⟨hcut, hspl, hunr, hτ⟩
  obtain ⟨k₁, h01, hk⟩ := hd hF hS hE hC hB B Δ hR D₀ 𝓦 hW henl h n C τ hP k₀
  obtain ⟨k, h1k, hcard⟩ := mu hF hC B Δ D₀ 𝓦 hW n k₁
  obtain ⟨γ, hγ, hdesc⟩ := hk k h1k hcard
  exact ⟨k, h01.trans h1k, hcard, γ, hγ,
    fun Q _ hQ hQP => het hF hS hE hC hB B Δ hR D₀ 𝓦 hW henl h n C τ hP k Q hQ hQP, hdesc⟩
end

theorem _root_.ArtinGalois.ReciprocityTheoremAssembly.n_K_l5_holds : ArtinGalois.ReciprocityTheoremAssembly.N_K_l5 := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.N_K_l5
  intro _
  exact cyclicDescent_of_etale_of_descent (et ArtinGalois.ReciprocityTheoremAssembly.n_CycJoin_holds ple)
    (desc (gam ArtinGalois.ReciprocityTheoremAssembly.n_CycJoin_holds ArtinGaloisProofs.rk_l5.forallGeneratorHeckeCompatible_holds ArtinGaloisProofs.rk_l5.n_GamCoord_holds) ArtinGaloisProofs.rk_l5.forallFamilyDescent_holds)

end ArtinGaloisProofs.rk_l5
