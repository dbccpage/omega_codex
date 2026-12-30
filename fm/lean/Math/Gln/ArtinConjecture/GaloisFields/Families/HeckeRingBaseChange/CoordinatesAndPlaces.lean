import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemLemmas
import Gln.ArtinConjecture.GaloisFields.Families.HeckeRingBaseChange.CoordinatesCoefficientChange
import Gln.ArtinConjecture.GaloisFields.Families.HeckeRingBaseChange.PlacesFromSequences
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R Filter
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly

theorem m_coord_holds : ArtinGalois.ReciprocityTheoremAssembly.M_coord := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.M_coord
  intro _ _ B c c' k k' hc h G _ _ m b e e' hk hk' he he'
  exact ArtinGaloisProofs.CoordinateCoefficientChange.coord c c' k k' hc h G m b e e' hk hk' he he'

theorem placeConjugateToSequenceLimit_holds : ArtinGalois.ReciprocityTheoremAssembly.PlaceConjugateToSequenceLimit := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.PlaceConjugateToSequenceLimit
  intro _ _ B Δ D A S c Λ _ f w
  exact ArtinGaloisProofs.CoordinateCoefficientChange.core (D.lev Λ.S Λ.h Λ.hq Λ.nn Λ.hnn) S f.F f.K f.R w

end ArtinGalois.ReciprocityTheoremAssembly
