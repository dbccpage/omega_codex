import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.ConjugateInertia
set_option autoImplicit false

theorem ArtinGalois.Fam.InertiaFiniteIndex.inertiaImageSmallPlace_holds : ArtinGalois.Fam.InertiaFiniteIndex.InertiaImageSmallPlace := by
  unfold ArtinGalois.Fam.InertiaFiniteIndex.InertiaImageSmallPlace
  intro B D A _ ar ε r hl P hP hcase h hh
  rcases hcase with h1 | h2
  · exact Subgroup.subset_closure (ArtinGaloisProofs.InertiaWeilLift.case1 A hl.1 hP h1 hh)
  · exact ArtinGaloisProofs.InertiaWeilLift.case2 A hl.1 hP h2 hh
