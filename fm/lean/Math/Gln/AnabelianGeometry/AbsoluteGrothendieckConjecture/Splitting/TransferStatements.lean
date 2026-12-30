import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Assembly.TowerElevation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Assembly.RankBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Tower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Tower.StableQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Vanishing.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.InvariantMeasures.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ProjectorExtension.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TraceForm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointOrthogonality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RankOneSenWeight.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainAction.DualityAxioms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.GenericRank.Attained
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.LocalisedRelation.Main

namespace AbsoluteGrothendieck.WeightTowerSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem open_subgroup_inherits_hypotheses : UniformWeightSurfaceGroups.SubAuxiliaryStatement p := Sub.openSubgroupInheritsHypotheses_holds₂ p
theorem weight_set_symmetric : UniformWeightSurfaceGroups.SymAuxiliaryStatement p := Sub.weightSetSymmetric_holds p
theorem towerProperty_holds₇ : UniformWeightSurfaceGroups.TowerProperty p := SplittingTower₂.tw_Tow p (open_subgroup_inherits_hypotheses p) (weight_set_symmetric p)
theorem w96_Fact : Fact_Cut p := Fact.iwasawa_power_series_factorial p
theorem w96_Cnt : Cnt_Cut p := Fact.coprime_family_common_zeros_count p
theorem groupBasisCoefficientBound_holds : GroupBasisCoefficientBound p := WeightVanishing.characterBasisValues_holds
theorem order_one_function_vanishing : Van_Cut p := WeightVanishing.order_one_function_vanishing_of_hypothesis (groupBasisCoefficientBound_holds p)
theorem w96_Lnk : Lnk_Cut p := RankOneSenWeight.rankOne_senWeight_holds
theorem w96_Cob : Cob_Cut p := InvariantMeasures.cocycle_eq_groupLike_mul_coboundary
theorem w96_Mea : Mea_Cut p := InvariantMeasures.invariant_measure_eq_point_mass
theorem koszul_lemma_holds : Kos_Cut p := Ext.ex_Kos p
theorem generic_ranks_attained : Gen_Cut p := GenericRank₂.generic_ranks_attained_off_codim_one
theorem w96_Pt : Pt_Cut p := Pt.pt_Pt p
theorem relation_mem_after_localisation : R1_Cut p := R1.localisedRelation_of_pointWeights p (w96_Pt p)
theorem w96_Det1 : TraceFormAndProjector p := Det1.traceFormAndProjector_of_factorial_of_koszul p (w96_Fact p) (koszul_lemma_holds p)
theorem w96_Ext : Ext_Cut p := Ext.ex_Ext p (w96_Pt p)
theorem w96_Deg : Deg_Cut p := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP hU hM hMU hS hS' =>
  Sub.exists_ne_zero_cupForm_multiplier p hP hU hM hMU hS hS'
theorem w96_Quo : Quo_Cut p := SplittingTower₂.tw_quo p
theorem floorSatisfiesDuality_holds : FloorSatisfiesDuality p := Real.floorSatisfiesDuality_holds₂
theorem weights_at_torsion_points_hold : TorsionPointWeightsExist p := TorsionPointWeights.torsionPointWeights_of_tower_of_duality p (open_subgroup_inherits_hypotheses p) (towerProperty_holds₇ p) (floorSatisfiesDuality_holds p)
theorem w96_Shp : Shp_Cut p := CharacterSplitting.sh_Shp (floorSatisfiesDuality_holds p)
theorem w96_Tr : Tr_Cut p := SplittingAssembly.as_tr

end
end AbsoluteGrothendieck.WeightTowerSplitting
