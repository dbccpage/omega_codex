import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.PlacesComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation

namespace PadicSections
namespace B

theorem Bridge_unif : PlaceHasUniformizer := fun k _ _ F _ _ _ _ _ V => by
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ResiduesAndForms.C.Res.exists_isUnif_thm (Bridge_place k F V)
  exact ⟨t, (Bridge_isUnif_iff V t).2 ht⟩

end B
end PadicSections
