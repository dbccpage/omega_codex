import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.HypothesesFromConverse
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.LocalEquivalence

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms
variable (p : ℕ) [Fact p.Prime]

theorem isomorphism_hypotheses_hold : In p := hypotheses_of_localTheoremConverse p (CurveSurfaceGroup.localTheoremConverse_holds₄ p)
theorem riemannHurwitzWithPoints_holds : RiemannHurwitzWithPoints := curveIso_riemannHurwitz_with_points
theorem cuspTowerTransport_holds : CuspTowerTransport p := cuspTowerTransport_deduced (isomorphism_hypotheses_hold p)
theorem cuspSectionTransport_holds : CuspSectionTransport p := cuspSectionTransport_deduced (isomorphism_hypotheses_hold p)
theorem towerTransport_holds : TowerTransport p := towerTransport_deduced (isomorphism_hypotheses_hold p)
theorem tower_uniqueness_holds : Uniqueness₂ p := tower_uniqueness_deduced (isomorphism_hypotheses_hold p)
theorem towerRigidity_holds : TowerRigidity p := towerRigidity_deduced (isomorphism_hypotheses_hold p)
theorem towerProperty_holds₅ : TowerProperty p := towerProperty_deduced (isomorphism_hypotheses_hold p)
theorem curveGivesTower_holds₄ : CurveStatement p := curveGivesTower_deduced (isomorphism_hypotheses_hold p)
theorem groupIsoFromFieldIso_holds : GroupIsoFromFieldIso p := groupIsoFromFieldIso_deduced (isomorphism_hypotheses_hold p)
theorem groupIsoFromFieldIsoPosCusps_holds : GroupIsoFromFieldIsoPosCusps p := groupIsoFromFieldIsoPosCusps_deduced (isomorphism_hypotheses_hold p)
theorem curveIsoIffGroupIso_holds : CurveIsoIffGroupIso p := curveIsoIffGroupIso_deduced (isomorphism_hypotheses_hold p)
theorem curveIsoIffGroupIsoPosCusps_holds : CurveIsoIffGroupIsoPosCusps p := curveIsoIffGroupIsoPosCusps_deduced (isomorphism_hypotheses_hold p)
theorem descentTheorem_holds₅ : DescentTheorem p := descentTheorem_deduced (isomorphism_hypotheses_hold p)
theorem curveDescentPosCusps_holds : CurveDescentPosCusps p := curveDescentPosCusps_deduced (isomorphism_hypotheses_hold p)
theorem localTheoremOneCusp_holds : LocalTheoremOneCusp p := curveIso_local_theorem_one_cusp (isomorphism_hypotheses_hold p) (anyGenus_localTheorem p)
theorem localTheoremPositiveCusps_holds : LocalTheoremPositiveCusps p := localTheoremPositiveCusps_deduced (isomorphism_hypotheses_hold p) (anyGenus_localTheorem p)
theorem centralisers_torsion_holds : Zen_Cut p := centralisers_torsion_deduced (isomorphism_hypotheses_hold p)
theorem ratioFieldUnionStableFaithful_holds : RatioFieldUnionStableFaithful p := ratioFieldUnionStableFaithful_deduced (isomorphism_hypotheses_hold p)
theorem faithfulStableSubfieldEqTop_holds : FaithfulStableSubfieldEqTop p := faithfulStableSubfieldEqTop_deduced (isomorphism_hypotheses_hold p)
theorem place_stabilisers_holds : Plc_Cut p := place_stabilisers_deduced (isomorphism_hypotheses_hold p)
theorem curveSectionGivesTower_holds : CurveSectionGivesTower p := curveIso_section_gives_tower (isomorphism_hypotheses_hold p)
theorem cuspSectionOpenSubgroup_holds : CuspSectionOpenSubgroup p := cuspSectionOpenSubgroup_of_hypotheses (isomorphism_hypotheses_hold p)
theorem field_isomorphisms_holds : Fun_Cut p := field_isomorphisms_deduced (isomorphism_hypotheses_hold p)
theorem stable_open_subgroup_holds : Sub_Cut p := stable_open_subgroup_deduced (isomorphism_hypotheses_hold p)
theorem quotient_tower_holds : Quot_Cut p := quotient_tower_deduced (isomorphism_hypotheses_hold p)
theorem oneCuspConclusion_holds : OneCuspConclusion p := oneCuspConclusion_deduced (isomorphism_hypotheses_hold p)
theorem stableOpenNormalSubgroups_holds : StableOpenNormalSubgroups₂ p := stableOpenNormalSubgroups_deduced (isomorphism_hypotheses_hold p)
theorem tower_restriction_holds : Res_Cut p := tower_restriction_deduced (isomorphism_hypotheses_hold p)

end AbsoluteGrothendieck.ProPCurveIsomorphisms
