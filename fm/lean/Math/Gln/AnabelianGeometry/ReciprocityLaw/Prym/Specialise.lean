import Gln.AnabelianGeometry.ReciprocityLaw.Prym.SpecialiseJoin
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.SpecialiseTower

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym

theorem specialisation : Specialisation :=
  Specialise.specialisation_of Specialise.decompositionSurjects

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
