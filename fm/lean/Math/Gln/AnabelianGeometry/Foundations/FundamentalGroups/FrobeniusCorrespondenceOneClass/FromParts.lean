import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.ProRAndPositiveDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.ProLDegreeZero

noncomputable section

namespace PadicSections
namespace G

open HE

theorem partnerOneClass_of_parts (hComp : AbsoluteGaloisCompact) (hF : ConstantDegreeExists) (hU : ConstantDegreeUnique) (hDE : C3DegEq)
    (hC1 : CyclicClassLocallyConstant) (hRt : C3Roots) (hMo : C3Mono) (hBar : GeometricPartInEveryLevelGroup) (hNat : ConjugateOfPositiveDegree) : FrobeniusCorrespondenceLevelClause := by
  intro hR1 _ p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 MD hB hLev hC2
    m' b hm g hg hcase x hx x' hx'
  have hxU := levelPartnersInLevelGroup_holds p l K D e1 t m' b g x hx
  have hxU' := levelPartnersInLevelGroup_holds p l K D e1 t m' b g x' hx'
  have hconj : IsConj (⟨x, hxU⟩ : LevelConstantsFixingSubgroup p l D e1 m' b) ⟨x', hxU'⟩ := by
    rcases hcase with ⟨hpg, hbar⟩ | ⟨r, v, hr, _, hpr, hv⟩ | ⟨d, hd, hgd⟩
    · exact partners_oneClass_of_proL_degree_zero hRt hMo hBar hComp hF hU hDE hC1 hR1 hl hpl hK hR hKo ht htc he1 hB hm hg
        hLev hC2 hpg hbar _ _ hx hx'
    · exact partners_oneClass_of_proR hComp hF hU hDE hC1 hR1 hl hpl hK hR hKo ht htc he1 hB hm hg
        r v hr hpr hv _ _ hx hx'
    · exact partners_oneClass_of_pos_degree hNat hComp hF hU hDE hC1 hR1 hl hpl hK hR hKo ht htc he1 hB hm hg
        d hd hgd _ _ hx hx'
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  refine ⟨c, c.2, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm

end G
end PadicSections

end
