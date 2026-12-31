import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientEnlargement.UniversalCharacterCoordinates
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientEnlargement.BasisAndExtension
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.ReciprocityTheoremAssembly.n_K_coord_holds : ArtinGalois.ReciprocityTheoremAssembly.N_K_coord := by
  intro _
  unfold ArtinGalois.ReciprocityTheoremAssembly.K_coord
  intro hF B
  exact ⟨fun c => ArtinGaloisProofs.rk_coord.exists_coefficientRing_eq_integers hF.coefficientRingProperties₂ c, fun D => ArtinGaloisProofs.rk_coord.exists_bas hF.weightRingProperties₂ D,
    fun c k hk G _ _ m b => ArtinGaloisProofs.rk_coord.coord_holds c k hk G m b,
    fun Δ c T => ArtinGaloisProofs.rk_coord.exists_big Δ c T⟩
