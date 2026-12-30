import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.LimitsOfConjugates
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.InclusionInLevelZero
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic

noncomputable section

namespace PadicSections
namespace G
namespace LevelConjugacyAssembly
open HE

theorem levelConjugacyCompatibility_of_parts (hCF : LevelZeroConjugationFacts.AlgebraicConstantsFinite) (hFE : LevelZeroConjugationFacts.FiniteFieldEmbeddingsFrobenius)
    (hFS : LevelZeroConjugationFacts.FrobeniusOnConstantsExists) (hRF : LevelZeroConjugationFacts.DecompositionFixesLevelField)
    (hTC : LevelZeroConjugationFacts.CompactConjugateLimit) : LevelConjugacyCompatibility := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 MD
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hp0 := datum_natCast_char_eq_zero (ka := ka) D hR
  have hO := hR.2.1
  refine ⟨fun m' b m'' b' _ hm' hb => ⟨LevelMonotonicity.partnerPairLimitSetOfLevel_anti p l D hO e1 t hm' hb, fun g hg x =>
    ⟨fun hx => ?_, fun ⟨c, hc, y, hy, hxy⟩ => ?_⟩⟩,
    fun m' b hm => LevelCorrespondenceInclusion.sub_cc0 p l D hO hp0 e1 t hm b⟩
  · obtain ⟨c, hc, y, hy, h⟩ := LevelConjugateLimits.fwd hCF hFE hFS hRF hTC p l D hl hpl hR hp0 e1 he1 t m' b
      m'' b' hm' hb g hg x hx
    exact ⟨c, hc, y, hy, h⟩
  · rw [hxy]
    exact PartnerConjugation.correspondenceConjInvariant_holds K p D e1 t _ _ g y c (LevelMonotonicity.partnerPairLimitSetOfLevel_anti p l D hO e1 t hm' hb hy) hc

end LevelConjugacyAssembly
end G
end PadicSections

end
