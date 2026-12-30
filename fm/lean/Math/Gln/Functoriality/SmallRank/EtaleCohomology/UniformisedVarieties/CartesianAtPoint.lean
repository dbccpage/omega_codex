import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.InhomogeneousCochains
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.FreeGenerator
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology

theorem stPt (Λ : Type) [CommRing Λ] : StPt Λ := fun _ _ _ q V s t v hv e he hs =>
  CartesianRestriction.isCartesianOfDegree_res q V s t v hv e he hs

end UniformisedCohomology
