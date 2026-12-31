import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.TwoGeneratorIdeal.PowersSeparated

namespace PadicSections.G.HilbertFormsHodgeTate

theorem twoGeneratorIdeal_holds : RegularSequenceIdealPowers := by
  intro A O _ _ _ pr p T hker hnzd hT
  refine ⟨?_, fun hA hO => PadicSections.G.IdealColonSeparation.sep pr p T hker hnzd hT hA hO⟩
  rintro n a (h | h)
  · exact PadicSections.G.IdealColonSeparation.colon_p pr p T hker hnzd hT n a h
  · exact PadicSections.G.IdealColonSeparation.colon_T pr p T hker hnzd hT n a h

end PadicSections.G.HilbertFormsHodgeTate
