import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Conjugates
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.TwistedHomologyOfLevels

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Count

theorem markedMembersAgree_two_of [Forms.Rigidity.RiemannExistence] (agree : CurveMembersAgreeAtTwo)
    (density : LevelsHaveBigMonodromy) : ProP.Cusps.MarkedMembersAgree 2 := by
  intro g P K _ _ X m ι C Ψ hg hP hm hC hΨ
  filter_upwards [ProP.Density.eventually_isDeep C hg hP, density g P C hg hP] with V ⟨g', deep⟩ big
  have := Descent.Levels.compactSpace_openSubgroup V.toOpenSubgroup
  exact agree g' V.toSubgroup K X (m.restrict _ V.isOpen) ι (C.restrict V.toOpenSubgroup) _
    (le_trans (by norm_num) deep.six_le) deep.surface
    ⟨hm.1, hm.2, fun θ => (hm.3 θ).elim fun D hD => ⟨D.restrict V.toOpenSubgroup, hD.restrict V.isOpen⟩⟩
    (hC.restrict V.isOpen) (hΨ.restrict V.isOpen) big

end MainClauses.AnabelianReciprocity.ProP.Two.Count
