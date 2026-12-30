import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.Reduction
import Gln.AnabelianGeometry.Foundations.Valuations.RootReduction.Independence
import Gln.AnabelianGeometry.Foundations.Valuations.RootReduction.Locality
import Gln.AnabelianGeometry.Foundations.Valuations.RootReduction.Subgroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.RootsOfUnitySurjective
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.Divisibility

noncomputable section

namespace PadicSections
namespace G

theorem rootCharacterSum_of_factorization_of_reduction (hF : Rc2Fac) (hA : Rc2RedA2) : RootC2 :=
  rootC2_of_leaves rc2Indep_holds rc2Loc_holds rc2Sub_holds hF
    (rc2Red_of hF hA cLStarA1_holds rootsFieldUnitsOrderDvdAtFrobenius_holds) rc2Split2_holds

end G
end PadicSections

end
