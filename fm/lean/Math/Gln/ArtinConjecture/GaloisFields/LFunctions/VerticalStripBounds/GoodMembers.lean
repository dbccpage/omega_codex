import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.FiniteFloors
import Gln.ArtinConjecture.GaloisFields.LFunctions.VerticalStripBounds.GoodMembersOfFinite
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGalois.OftenGoodFiniteFloors

theorem oftenGoodOfFloorFinite_holds : OftenGoodOfFloorFinite := fun hfin h13 => ArtinGaloisProofs.GoodMembersOfFinite.of_finite hfin h13

end ArtinGalois.OftenGoodFiniteFloors
