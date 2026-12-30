import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
namespace ArtinGalois.EN
open ArtinGalois.Pair ArtinGalois.InducedDatumApproximation

theorem towerInducibilityOfTensorProduct_holds : ArtinGalois.EN.TowerInducibilityOfTensorProduct := by
  unfold ArtinGalois.EN.TowerInducibilityOfTensorProduct
  intro hTP hCore h1 h2
  intro k k' L K _ _ _ hS hB hH f hf
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  refine hCore k K (hTP k) ?_ f hf
  intro B hSph
  exact ⟨(h2 k k' L K hS hB hH B hSph).1, h1 k k' L K hS hB hH B hSph, (h2 k k' L K hS hB hH B hSph).2⟩

end ArtinGalois.EN
