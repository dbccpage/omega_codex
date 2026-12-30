import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.WeightZeroTorus
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem cochainBasisOfTorusAndRootParts_holds : ArtinGalois.HarmonicFormComparison.CochainBasisOfTorusAndRootParts := by
  unfold ArtinGalois.HarmonicFormComparison.CochainBasisOfTorusAndRootParts
  intro hS ha hm
  unfold ArtinGalois.HarmonicFormComparison.CochB1
  intro hP B D hG
  obtain ⟨h1, h2, h3⟩ := ha hS D hG
  exact ⟨WeightZeroTorusDual D, inferInstance, inferInstance, inferInstance, torusDualRightAction D, h1, h2, h3, hm hP D hG⟩

end ArtinGalois.HarmonicFormComparison
