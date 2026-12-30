import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReduction.PointPushing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.RestrictionToTower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.ConjugateUnderLift
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.CombinedStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.FunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.Continuity

namespace PadicSections
namespace G

theorem pushOnDecompositionAllTowers_of_reduction (hgen : GenusInvariantUnderConstantExtension) (hL : DivisibleDivisorFunctionLifting) (hPl : TowerPlaceReduction)
    (hJ : LiftConjPreservesCharOnJ) (hIoD : EmbeddedLayerLinearlyDisjoint) (hFg : TowerGroupTopologicallyFG)
    (hSR : CRdSixC2SecResStmt) : pushOnDatumQuotientAllTowers := by
  obtain ⟨hRP, hRU, -⟩ := F0_holds
  have hC3 : ConstantReductionRankOne := constantCurve_goodReduction_of_genus_invariant hgen hRP hRU
  obtain ⟨hLim, hBase⟩ := towerReduction_and_base_of_lifting hgen hL hPl
  have hIo : TowerEmbeddingExists := towerEmbedding_of_reduction_inputs hgen hRP hRU hBase
  have hPt : TowerPlacesOverPoints := tower_places_of_linearDisjoint hIoD
  have hExt : TowerAutomorphismExtension := automorphismExtension_of_embedding_of_points hIo hPt
  have hFac : TrivialLiftActsInner := innerAction_of_split_frattini (proLFinitelyGenerated_and_towerGaloisProperty hIo hLim hC3 hFg).1 hJ
    (conj_lift_fixes_characters_trivial_on_kernel hExt) towerGaloisProperty_main hExt hLim hC3
  obtain ⟨hNe, hCo, hRe, hEx, hOE⟩ := lifts_nonempty_continuous_restrict_extend
  exact push_and_section_of_steps restriction_preserves_tower_image hNe liftPreservesGeneratorConjugacy_main hCo
    (lift_section_of_restriction_continuity restriction_preserves_tower_image baseChange_isFunField lift_section_continuous hSR) hRe hEx hOE
    constantFieldExtension_exists hC3 hExt residueAutomorphismInduced_holds₂ hFac (liftContinuity_of_extension hExt) gaussRing_preserved hPt hLim
    hIo rank_one_over_place

end G
end PadicSections
