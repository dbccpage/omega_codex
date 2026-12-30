import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ExactBaseChange.Existence
set_option autoImplicit false

theorem ArtinGalois.InducedOftenGood.bCExact_holds : ArtinGalois.InducedOftenGood.BCExact := by
  unfold ArtinGalois.InducedOftenGood.BCExact
  intro htemperedMember hSubgroupTreeOfCharts hMain _ _ _ _ hA12 hNP k k' L K _ _ _ _ hS T Tw _ _
  exact ⟨0, fun e _ t ht => ArtinGaloisProofs.BaseChangeExactness.main htemperedMember hSubgroupTreeOfCharts hMain hA12 hNP hS T Tw e t ht⟩
