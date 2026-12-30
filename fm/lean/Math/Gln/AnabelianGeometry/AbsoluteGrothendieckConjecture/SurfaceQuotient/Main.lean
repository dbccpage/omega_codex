import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Assembly.Demushkin
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Assembly.GroupStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.EquivariantExtension.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RelatorObstruction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Conclusion.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ClassNonvanishing.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.OneRelator.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RankDivisibility.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RankDivisibility.PowerSeriesRank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DiscriminantExponent.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.GramMatrix.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Shapiro.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.Main

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem openSubgroupFormUnitIndex_holds₂ : OpenSubgroupFormUnitIndex p := as_cov p
theorem shapiro_formSumOfTranslates_holds : ShapiroFormSumOfTranslates p := formSumOfTranslates_shapiro p
theorem surfaceGroupFreeCoverExists_holds₂ : SurfaceGroupFreeCoverExists p := surfaceGroupFreeCoverExists_holds p
theorem w97_Hext : H2_Cut := as_h2
theorem surfaceQuotient_relator_obstruction : CorestrictedCupProductUnitMulForm p := relator_obstruction p
theorem surfaceQuotient_integral_classes : Lam_Cut p := lm_lam p
theorem surfaceQuotient_torsion_free_classes : FixedClassFamilyModPNonzero p := torsion_free_classes p
theorem surfaceQuotient_one_relator : One_Cut p := on_one p
theorem w97_Cl : Cl_Cut p := cl_cl p
theorem w97_End : End_Cut p := surface_quotient_conclusion p
theorem groupProperty_holds₄ : GroupProperty p :=
  as_grp p (surfaceGroupFreeCoverExists_holds₂ p) (surfaceQuotient_relator_obstruction p) (surfaceQuotient_integral_classes p) (surfaceQuotient_torsion_free_classes p) (surfaceQuotient_one_relator p) (w97_Cl p) (w97_End p)
theorem surfaceQuotient_index_dvd_rank : Div_Cut p := index_dvd_rank p
theorem surfaceQuotient_rank_divisibility_powerSeries : SemilinearDivisibilityOverGroupRing p := rank_divisibility_powerSeries p
theorem surfaceQuotient_discriminant_exponent : Exp_Cut p := discriminantExponent_holds p
theorem w97_Act : Act_Cut p := ac_act p
theorem towerIndexPChains_holds₂ : TowerIndexPChains p := towerIndexPChains_holds p
theorem w97_DvL : FloorRanksDivisibleByIndex p := rankDivisibilityLevel_holds p
theorem surfaceQuotient_level_raising : Up_Cut p := up_up p
theorem surfaceQuotient_first_gram_matrix : FirstGramMatrixNonorthogonalForms p := first_gram_matrix p
theorem surfaceQuotient_projector_extension : Ext_Cut p := ex_ext p
theorem highFloorsToFiniteModules_holds : HighFloorsToFiniteModules p := equivariantExtension_holds p
theorem ranksOfTower_holds : RanksOfTower p := as_rk p (w97_Act p) (surfaceQuotient_rank_divisibility_powerSeries p) (surfaceQuotient_index_dvd_rank p)
theorem demushkin_surfaceQuotientOfSplitting_holds : DemushkinSurfaceQuotientOfSplitting p :=
  demushkin_surfaceQuotientOfSplitting_of_groupProperty p (w97_Act p) (surfaceQuotient_rank_divisibility_powerSeries p) (surfaceQuotient_index_dvd_rank p) (surfaceQuotient_discriminant_exponent p) (surfaceQuotient_level_raising p) (surfaceQuotient_first_gram_matrix p) (surfaceQuotient_projector_extension p) (highFloorsToFiniteModules_holds p) (groupProperty_holds₄ p)
theorem demushkin_allQuotientsSurfaceGroups_of_splittingProperty (hSub : UniformWeightSurfaceGroups.SubAuxiliaryStatement p) (hSym : UniformWeightSurfaceGroups.SymAuxiliaryStatement p) (hTow : UniformWeightSurfaceGroups.TowerProperty p) (hSpl : UniformWeightSurfaceGroups.SplittingProperty p)
    (hPDQ : UniformWeights.FreeQuotientIsSurfaceGroup p) : UniformWeights.DemushkinAllQuotientsSurfaceGroups p := demushkin_surfaceQuotientOfSplitting_holds p hSub hSym hTow (shapiro_formSumOfTranslates_holds p) hSpl hPDQ

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
