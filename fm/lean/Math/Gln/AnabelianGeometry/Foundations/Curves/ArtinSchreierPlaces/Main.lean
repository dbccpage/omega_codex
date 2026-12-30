import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.OfUniqueness
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.AffineUniqueness

noncomputable section

namespace PadicSections
namespace G

theorem artinSchreierAffinePlaceUnique_holds : ArtinSchreierAffinePlaceUnique := by
  intro p hp k _ _ _ f hf hpd Y _ _ z y hz hrel hgen a b hab V W hV hW
  exact artinSchreier_affine_place_eq p hp k f hf hpd Y z y hz hrel hgen a b hab V W hV hW

theorem artinSchreier_places : ArtinSchreierPlaces := artinSchreier_places_of_affine_unique artinSchreierAffinePlaceUnique_holds

end G
end PadicSections
