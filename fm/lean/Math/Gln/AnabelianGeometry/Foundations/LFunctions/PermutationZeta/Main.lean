import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Coefficients
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.SingleOrbit
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Multiplicativity
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Induction

namespace PadicSections
namespace G

open HR
open Classical

theorem weightZetaRules_holds : WeightZetaRules := by
  intro k X _ ph hfin
  exact ⟨fun w a => weightZeta_mul_eq_rescale ph hfin w a,
    fun Y L hL hY hne hcard htr hst => weightZeta_indicator_orbit ph Y L hL hY hne hcard htr hst,
    fun w Y hst => weightZeta_eq_mul_indicator_compl ph hfin w Y hst,
    fun w O ρ π o0 f hfp hf hπ hw m => coeff_weightZeta_pow ph w O ρ π o0 f hfp hf hπ hw m,
    fun k' _ io w => map_weightZeta ph hfin k' io w,
    fun X' ph' ι w hι heq hw => weightZeta_comp_injective ph X' ph' ι w hι heq hw,
    weightZeta_zero ph,
    fun w => coeff_one_weightZeta ph w⟩

end G
end PadicSections
