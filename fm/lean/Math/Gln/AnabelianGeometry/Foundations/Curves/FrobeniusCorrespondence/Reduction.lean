import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.ConjugateSecond
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.KrullBasis
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.ConjugateFirst
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.Index

noncomputable section

namespace PadicSections
namespace G

theorem partnerBasic_of_constFinite_of_onto (hCF : LevelZeroConjugationFacts.AlgebraicConstantsFinite) (hO : PartnerExistsAtLevel) : LevelCorrespondenceBasic :=
  partnerBasic_of_level_clauses HE.partnerConjRightStable_holds partnerProfinitePowStable_holds (HE.generalLevelSubgroupIndex_of_constantsFinite hCF) HE.partnerConjLeftStableAtLevel_holds hO

end G
end PadicSections

end
