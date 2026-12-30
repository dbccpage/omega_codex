import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Centralisers.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerTransport.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerUniqueness.Uniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerUniqueness.Rigidity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.FormRatios.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.RiemannHurwitz.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableSubfield.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.PlaceStabilisers.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.CurveTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.CuspSection.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.FieldIsomorphisms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableOpenSubgroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.QuotientTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.OneCusp.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerRestriction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.Descent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.OneCuspLocal
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.OneCuspTowerComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.OneCuspIsomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.OpenSubgroup

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms
open AbsoluteGrothendieck.L1
variable {p : ℕ} [Fact p.Prime]

theorem curveIso_riemannHurwitz_with_points : RiemannHurwitzWithPoints := RiemannHurwitzWithPoints₂.riemannHurwitz_with_points
variable (h : In p)
include h
theorem centralisers_torsion_deduced : Zen_Cut p := Zn.centralizer_torsion_three_cusps h
theorem towerTransport_deduced : TowerTransport p := Tr.tower_transport h (centralisers_torsion_deduced h)
theorem tower_uniqueness_deduced : Uniqueness₂ p := TowerUniqueness.tower_uniqueness_of_hypotheses h
theorem towerRigidity_deduced : TowerRigidity p := TowerUniqueness.towerRigidity_of_hypotheses h
theorem cuspTowerTransport_deduced : CuspTowerTransport p := ProPIsomorphismAssembly.cuspTowerTransport_of_towerTransport h (centralisers_torsion_deduced h) (towerTransport_deduced h) (tower_uniqueness_deduced h) (towerRigidity_deduced h)
theorem ratioFieldUnionStableFaithful_deduced : RatioFieldUnionStableFaithful p := FormRatios.ratioFieldUnion_tower h (centralisers_torsion_deduced h)
theorem faithfulStableSubfieldEqTop_deduced : FaithfulStableSubfieldEqTop p := StableSubfield.stable_faithful_subfield_eq_top h (centralisers_torsion_deduced h) curveIso_riemannHurwitz_with_points
theorem towerProperty_deduced : TowerProperty p := ProPIsomorphismAssembly.towerProperty_of_faithful_stable_subfield (ratioFieldUnionStableFaithful_deduced h) (faithfulStableSubfieldEqTop_deduced h)
theorem place_stabilisers_deduced : Plc_Cut p := PlaceStabilisers.place_stabilizers h
theorem curveIso_section_gives_tower : CurveSectionGivesTower p := CurveTower.curve_section_gives_tower h (centralisers_torsion_deduced h) (place_stabilisers_deduced h)
theorem curveGivesTower_deduced : CurveStatement p := ProPIsomorphismAssembly.curveGivesTower_of_towerProperty (curveIso_section_gives_tower h) (towerProperty_deduced h)
theorem cuspSectionOpenSubgroup_of_hypotheses : CuspSectionOpenSubgroup p := Pr.exists_cusp_section_open_subgroup h
theorem field_isomorphisms_deduced : Fun_Cut p := Fn.field_iso_induces_group_iso h
theorem groupIsoFromFieldIso_deduced : GroupIsoFromFieldIso p := ProPIsomorphismAssembly.groupIsoFromFieldIso_of_cuspTowerTransport h (cuspTowerTransport_deduced h) (curveGivesTower_deduced h) (place_stabilisers_deduced h) (cuspSectionOpenSubgroup_of_hypotheses h)
theorem curveIsoIffGroupIso_deduced : CurveIsoIffGroupIso p := ProPIsomorphismAssembly.curveIsoIffGroupIso_of_groupIsoFromFieldIso h (centralisers_torsion_deduced h) (cuspSectionOpenSubgroup_of_hypotheses h) (field_isomorphisms_deduced h) (groupIsoFromFieldIso_deduced h)
theorem descentTheorem_deduced : DescentTheorem p := ProPIsomorphismAssembly.descentTheorem_of_groupIsoFromFieldIso h (place_stabilisers_deduced h) (cuspSectionOpenSubgroup_of_hypotheses h) (groupIsoFromFieldIso_deduced h)
theorem stable_open_subgroup_deduced : Sub_Cut p := StableOpenSubgroup.exists_stable_open_subgroup_two_cusps h (centralisers_torsion_deduced h)
theorem quotient_tower_deduced : Quot_Cut p := QuotientTower.tower_quotient_open_normal h (centralisers_torsion_deduced h) (place_stabilisers_deduced h) curveIso_riemannHurwitz_with_points
theorem oneCuspConclusion_deduced : OneCuspConclusion p := En.oneCusp_conclusion_holds h (centralisers_torsion_deduced h)
theorem curveIso_local_theorem_one_cusp (hL : L1c p) : LocalTheoremOneCusp p :=
  ProPIsomorphismAssembly.local_theorem_one_cusp_good_section h hL (centralisers_torsion_deduced h) (stable_open_subgroup_deduced h) (descentTheorem_deduced h) (quotient_tower_deduced h) (towerProperty_deduced h) (oneCuspConclusion_deduced h)
theorem localTheoremPositiveCusps_deduced (hL : L1c p) : LocalTheoremPositiveCusps p := ProPIsomorphismAssembly.localTheoremPositiveCusps_of_oneCusp h hL (curveIso_local_theorem_one_cusp h hL)
theorem stableOpenNormalSubgroups_deduced : StableOpenNormalSubgroups₂ p := ProPIsomorphismAssembly.stableOpenNormalSubgroups_of_centralisers h (centralisers_torsion_deduced h)
theorem tower_restriction_deduced : Res_Cut p := TowerRestriction₂.restriction_full_tower_full h (centralisers_torsion_deduced h)
theorem cuspSectionTransport_deduced : CuspSectionTransport p := ProPIsomorphismAssembly.cuspSectionTransport_of_cuspTowerTransport h (centralisers_torsion_deduced h) (cuspTowerTransport_deduced h) (stableOpenNormalSubgroups_deduced h) (tower_restriction_deduced h)
theorem groupIsoFromFieldIsoPosCusps_deduced : GroupIsoFromFieldIsoPosCusps p := ProPIsomorphismAssembly.groupIsoFromFieldIsoPosCusps_of_transport h (cuspSectionTransport_deduced h) (curveGivesTower_deduced h) (place_stabilisers_deduced h) (cuspSectionOpenSubgroup_of_hypotheses h)
theorem curveIsoIffGroupIsoPosCusps_deduced : CurveIsoIffGroupIsoPosCusps p := ProPIsomorphismAssembly.curveIsoIffGroupIsoPosCusps_of_groupIso h (centralisers_torsion_deduced h) (cuspSectionOpenSubgroup_of_hypotheses h) (field_isomorphisms_deduced h) (groupIsoFromFieldIsoPosCusps_deduced h)
theorem curveDescentPosCusps_deduced : CurveDescentPosCusps p := ProPIsomorphismAssembly.curveDescentPosCusps_of_groupIso h (place_stabilisers_deduced h) (cuspSectionOpenSubgroup_of_hypotheses h) (groupIsoFromFieldIsoPosCusps_deduced h)

end AbsoluteGrothendieck.ProPCurveIsomorphisms
