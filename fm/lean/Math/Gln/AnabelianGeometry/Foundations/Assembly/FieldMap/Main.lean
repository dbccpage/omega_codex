import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.PowerOfSeparable
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.Multiplicative
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.AddOne
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.ValuationRings

namespace PadicSections
namespace G

theorem fieldMapInputs_holds (l : ℕ) (k L k' L' : Type) [Field k] [Field L] [Algebra k L] [Field k']
    [Field L'] [Algebra k' L'] : FieldMapInputs l k L k' L' where
  cover := fibrePropertyOf_of_kummerCoversMatch l k L k' L'
  fibAll := fun be I hc => by
    have := I.closed
    exact fibAll_of l k L k' L' (nonconstIsPowOfReducedFibres_of_isFunField k L I.fun_field) be I hc
  mul := exists_isMultiplicativeDivisorMap l k L k' L'
  add_one := fieldMap_one_add l k L k' L'
  place := mem_place_iff_map_mem_of_divisorPushforward l k L k' L'

end G
end PadicSections
