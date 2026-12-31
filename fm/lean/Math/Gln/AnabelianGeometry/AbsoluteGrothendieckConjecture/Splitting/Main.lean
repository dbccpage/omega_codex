import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TransferStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainAction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.GenericRank.RadicalIndexBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.Rank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.DeterminantWeight.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TraceFormWeight.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.RankBoundMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TrivialCharacterBasis.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.GaussNorms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Assembly.Gram

namespace AbsoluteGrothendieck.WeightTowerSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem w96_Real : Real_Cut p := Real.re_Real (open_subgroup_inherits_hypotheses p)
theorem w96_Rank : Rank_Cut p := Det2.radicalRank_of_generic_of_torsionPoint (generic_ranks_attained p) (w96_Pt p)
theorem w96_Dp : Dp_Cut p := Det3.determinant_weight_on_stable_cycles
theorem w96_Det2 : TraceFormSemiInvariantWeight p := Det4.traceFormSemiInvariantWeight_of_factorial_of_koszul p (w96_Fact p) (koszul_lemma_holds p) (w96_Dp p)
theorem radical_rank_bound : R_Cut p :=
  R.radicalRank_of_powerStep p (R.radicalRankPowerStep_of_rank_bounds p (w96_Pt p) (relation_mem_after_localisation p) (Cons.co_cons p) SplittingAssembly.as_gram (Bd.bd_Bd p)) (generic_ranks_attained p)
theorem splitting_on_nondegenerate_floor : Twelve_Cut p := SplittingAssembly.as_twelve (w96_Cnt p) (order_one_function_vanishing p) (w96_Lnk p) (w96_Cob p) (w96_Mea p)
  (w96_Rank p) (w96_Det1 p) (w96_Det2 p) (w96_Ext p)
theorem groupRankBound_holds : GroupRankBound p := SplittingAssembly.groupRankBound_of_floorSatisfiesDuality (weight_set_symmetric p) (towerProperty_holds₇ p) (w96_Quo p) (floorSatisfiesDuality_holds p) (w96_Real p) (weights_at_torsion_points_hold p)
  (w96_Pt p) (w96_Shp p) (generic_ranks_attained p) (radical_rank_bound p)
theorem radical_generic_rank_small : Small_Cut p :=
  GenericRank₂.radical_generic_rank_small_of_hypotheses p (towerProperty_holds₇ p) (open_subgroup_inherits_hypotheses p) (weight_set_symmetric p) (floorSatisfiesDuality_holds p) (generic_ranks_attained p) (w96_Shp p) (groupRankBound_holds p)
theorem openSubgroupFormUnitIndex_holds : SurfaceGroupFreeCover.OpenSubgroupFormUnitIndex p := fun _ _ _ _ _ _ _ _ _ _ W _ _ _ hP hS hW hS' => by
  obtain ⟨u, hu⟩ := Sub.cupForm_open_subgroup_eq_unit_mul_relIndex_mul p hP isOpen_univ hW le_top hS hS'
  exact ⟨u, fun l l' hl hl' => by rw [hu l l' hl hl', Subgroup.relIndex_top_right]⟩
theorem w96_Elv_of (hRk : UniformWeightSurfaceGroups.InvariantRankDivisibleByIndex p) (hAct : SurfaceGroupFreeCover.Act_Cut p) : Elv_Cut p :=
  SplittingAssembly.towerElevation_of_floorSatisfiesDuality (open_subgroup_inherits_hypotheses p) (towerProperty_holds₇ p) hRk (openSubgroupFormUnitIndex_holds p) hAct (floorSatisfiesDuality_holds p) (radical_generic_rank_small p)
theorem splittingAnyWeights_of_rank_of_action (hRk : UniformWeightSurfaceGroups.InvariantRankDivisibleByIndex p) (hAct : SurfaceGroupFreeCover.Act_Cut p) : SplittingAssembly.SplittingAnyWeights p :=
  SplittingAssembly.as_fin (weight_set_symmetric p) (towerProperty_holds₇ p) (w96_Quo p) (floorSatisfiesDuality_holds p) (w96_Real p) (weights_at_torsion_points_hold p) (w96_Elv_of p hRk hAct)
    (splitting_on_nondegenerate_floor p)
theorem splittingProperty_of_rank_of_action (hRk : UniformWeightSurfaceGroups.InvariantRankDivisibleByIndex p) (hAct : SurfaceGroupFreeCover.Act_Cut p) : UniformWeightSurfaceGroups.SplittingProperty p :=
  SplittingAssembly.as_spl_of (splittingAnyWeights_of_rank_of_action p hRk hAct)

end
end AbsoluteGrothendieck.WeightTowerSplitting
