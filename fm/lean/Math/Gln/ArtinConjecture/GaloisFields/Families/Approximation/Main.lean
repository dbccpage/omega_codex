import Gln.ArtinConjecture.GaloisFields.Families.Approximation.FromHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyThroughBasePoint.RankComparison
set_option autoImplicit false

theorem ArtinGalois.Fam.classicalPointsOfIwasawa_holds : ArtinGalois.Fam.ClassicalPointsOfIwasawa := by
  unfold ArtinGalois.Fam.ClassicalPointsOfIwasawa
  intro hA hK3 hL _ h62 h71
  exact ArtinGaloisProofs.f7_73r.main hA hK3 hL h62 h71
