import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.InactiveCase
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.InertiaPart
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.ConstantFieldFinite

noncomputable section

namespace PadicSections
namespace G
namespace InertiaDichotomyDerivation

open HE

theorem inertiaPartnerDichotomy_of (hCF : LevelZeroConjugationFacts.AlgebraicConstantsFinite) (hL : ConjugatePartnerAllLevels) (hP : PartnerIsProL)
    (hDg : PartnerFixesConstants) : InertiaPartnerDichotomy := by
  refine inertiaPartnerDichotomy_of_halves (nontrivialPartnerGivesPlace_of_levels_inertia ?_ hL (PartnerInertiaDerivation.inert_of hP hDg)) TrivialPartnerCase.inact_holds
  intro p l _ hl hpl ka K _ _ _ _ D hR m' b
  have hchar : (p : D.Om) = 0 := datum_natCast_char_eq_zero (ka := ka) D hR
  haveI : CharP D.Om p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hchar
  exact LevelConstantsFiniteness.levelConstants_finite p l D hCF hl.pos hR.2.1 m' b

end InertiaDichotomyDerivation
end G
end PadicSections

end
