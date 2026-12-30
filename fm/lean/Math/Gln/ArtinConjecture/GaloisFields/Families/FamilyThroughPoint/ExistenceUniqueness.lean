import Gln.ArtinConjecture.GaloisFields.Statements.FamilyThroughBasePoint.RankComparison
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.GoodPoint
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam

theorem anchorFamilyUniqueOfInputs_holds : ArtinGalois.Fam.AnchorFamilyUniqueOfInputs := by
  unfold ArtinGalois.Fam.AnchorFamilyUniqueOfInputs ArtinGalois.Fam.AnchorFamilyExistsUnique
  intro _ hS hpt h61 h64 h65 h72 B D c H C hC _ hgal χ0 φ0 hA hsph hO _ _
  obtain ⟨y0, hy0⟩ := hpt B D c χ0 φ0 hA hsph hO
  exact ArtinGaloisProofs.f2_21xa.anchorFamilyExistsUnique_core hS h61 h64 h65 h72 C hC hgal hA hsph hO y0 hy0

end ArtinGalois.Fam
