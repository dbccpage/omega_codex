import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.WeakApproximation
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.ResidueFieldCard

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem base_holds : Base := by
  intro ka K _ _ _ _ hF
  obtain ⟨g, hg⟩ := exists_nat_isGenus hF
  exact ⟨exists_isUnif_of_isFunField₃ hF, fun D => (hg.1 D).1, PrincipalDivisorDegreeZero₃.riemannRochSpace_eq_bot_of_deg_neg₄ hF, PrincipalDivisorDegreeZero₃.finrank_riemannRochSpace_zero₃ hF,
    PadicSections.H.exists_divisor_of_ne_zero ka K hF, PrincipalDivisorDegreeZero₃.deg_zero hF,
    fun V => ⟨(PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF V).2, ResidueFieldCardPowDegree.card_res hF V⟩,
    WeakApproximationPlaces.approx hF, IdeleDivisorExistence.idDiv hF⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
