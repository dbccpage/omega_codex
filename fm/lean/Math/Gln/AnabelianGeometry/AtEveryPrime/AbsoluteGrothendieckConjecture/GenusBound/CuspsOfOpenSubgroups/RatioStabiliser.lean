import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.RatioStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.RatioStabiliserKeepsCusps

namespace AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.TowerFormsPoints.S8

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ratio_stabilizer_of_hypotheses_atEveryPrime (h : InAtEveryPrime p) : Fix_Cut_atEveryPrime p := by
  intro X A T V h2 hF hV h3
  exact ⟨subset_ratio_stabilizer_atEveryPrime h.w T hF hV, ⟨fxNAtEveryPrime T hF V, rfl⟩,
    fun V' hV' hle => curveFunctionField_le_of_le_atEveryPrime h.w.gal h.w.om T hV hV' hle, two_forms_of_three_cusps_atEveryPrime h.w T hF hV h3,
    fun Ω _ io io' hB hag => exists_mem_fix_of_agree_on_ratios_atEveryPrime h.w T V io io' hB hag,
    fun m hm => ⟨action_form_eq_of_mem_fix_atEveryPrime h.w T hF h2 hV hm, exists_eq_mul_cusp_of_mem_fix_atEveryPrime h.w T hF hV h3 hm⟩⟩

end

end AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
