import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.RootNumbering
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.ConstantRatios
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly Polynomial
noncomputable section

theorem ArtinGalois.ReciprocityTheoremAssembly.r15_3_holds : ArtinGalois.ReciprocityTheoremAssembly.R15_3 := by
  unfold R15_3
  intro hAlg h113 p _ 𝓦 hL hC i k w hw g hg L _ _ y hy
  obtain ⟨α, β, hα, hβ, hr⟩ := ArtinGaloisProofs.r15_3.ratios hAlg h113 𝓦 hL hC i k w hw g hg y hy
  exact ⟨α, β, hα, hβ, fun l => ArtinGaloisProofs.r15_3.constants hAlg (𝓦.ax i k) (hL.lev i k) hw g hg y hy α β hα hβ hr l⟩
