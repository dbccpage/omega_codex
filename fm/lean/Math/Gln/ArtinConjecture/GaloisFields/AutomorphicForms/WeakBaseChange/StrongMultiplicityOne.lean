import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.UnitarySumParameters
set_option autoImplicit false

theorem ArtinGalois.BEnd.strongMultiplicityOne_holds : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂ := by
  unfold ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂
  intro k _ S S' _ _ h h' H
  exact ArtinGaloisProofs.StrongMultiplicityOneUnitarySums.main S S' h h' H
