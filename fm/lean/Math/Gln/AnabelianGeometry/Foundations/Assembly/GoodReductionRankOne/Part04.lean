import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.Main
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.ProfiniteReduction
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.FiniteLayerReduction
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.ClosedNormalSubgroups
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.Transfer
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionLayer.FiniteIndex
import Gln.AnabelianGeometry.Foundations.Valuations.TrivialInertia.DecompositionEqInertia
import Gln.AnabelianGeometry.Foundations.Curves.GenusMonotone.ReductionBelow
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.Main
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.GaloisCorrespondence
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.TwoFieldBound
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.Main
import Gln.AnabelianGeometry.Foundations.Curves.ReductionGenusBound.Main
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.DecompositionConjugacy
import Gln.AnabelianGeometry.Foundations.Valuations.LayerStabilizer.Main
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionLayer.ReductionIsGood
import Gln.AnabelianGeometry.Foundations.Valuations.AbelianLayerFibre.Assembly
import Gln.AnabelianGeometry.Foundations.Valuations.AbelianLayerFibre.Extension
import Gln.AnabelianGeometry.Foundations.Valuations.AbelianLayerFibre.Fibre
import Gln.AnabelianGeometry.Foundations.Valuations.AbelianLayerFibre.GenusAssembly
import Gln.AnabelianGeometry.Foundations.Curves.AbelianHurwitz.Main
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.Main
import Gln.AnabelianGeometry.Foundations.Valuations.GoodRingUnion.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.EqualGeneraAssembly
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.FiniteLevel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.Compactness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.Assembly
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.Assembly
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.ResidueCurve
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.Algebraic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.LayerResidueGalois
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.Main
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReductionRankOne.Part03
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.Hurwitz

noncomputable section

namespace PadicSections
namespace G

theorem grdOne2R1_of_unr (hUnr : LayerResidueExtensionUnramified) : DecompositionImageCardLe :=
  GrdR1Glue_main profiniteImageBoundFromOpenQuotients_holds (decompositionImageBoundFiniteLayer_of_abelianLayer GrdR1Trans_holds (layer_decomposition_bound_of_residue_unramified hUnr))

theorem grdOne2R4_of_unr (hUnr : LayerResidueExtensionUnramified) : GoodReductionGeneraSumEq :=
  goodReductionGeneraSumEq_of_twoFieldBound GrdOne2D2_holds GrdOne2A0_holds GrdOne2R4Conj_holds
    (layerTwoFieldBound_of_freeAction_of_index GrdOne2R4HeartTwo_holds GrdOne2R4Cnt_holds
      (movesRingsOffDecompositionClosure_of_reduction_lemmas decomposition_eq_inertia_of_no_reduction reduction_descends_to_sublayer (grdOne2R1_of_unr hUnr) GrdOne2A0_holds))
    (grdOne2R1_of_unr hUnr)

theorem grdOne2StabF_of_unr (hUnr : LayerResidueExtensionUnramified) : StableRingGoodOnFiniteLayers :=
  grdOne2StabFRest_of GrdOne2A0_holds (grdOne2R1_of_unr hUnr) layerReductionIsGood_holds

theorem grdOne2Abv_of_unr (hUnr : LayerResidueExtensionUnramified) (hGR : GoodRingResidueExtension) : GoodRingsAboveInUnramifiedLayer :=
  grdOne2Abv_of GrdOne2R4Cnt_holds (grdOne2R4_of_unr hUnr) GrdOne2AbvExt_holds GrdOne2AbvFib_holds
    (grdOne2AbvGen_of hGR unramifiedAbelianHurwitz_holds)

theorem grdOne2Union_of_unr (hUnr : LayerResidueExtensionUnramified) (hGR : GoodRingResidueExtension) : ExistsRingGoodOnPositiveGenusLayers :=
  existsRingGoodOnPositiveGenusLayers_of_uniqueReduction (grdOne2R5_of (finiteLayerUniqueGoodReduction_of_hurwitz grdOne2N0_holds unramifiedLayerHurwitz_holds
    (grdOne2Abv_of_unr hUnr hGR) goodRingBelowUnramifiedLayer_holds (grdOne2R4_of_unr hUnr)))

theorem grdOne2Cusp_of_unr (hUnr : LayerResidueExtensionUnramified) (hFH : HurwitzCyclicLayerStep) : ReducedSurjectionCuspGroups :=
  cuspReduction_of_cuspLabelled (cuspLabelled_of_cuspFiniteLevel (cuspFiniteLevel_of_hurwitz_of_genus_eq hFH
    (of_stabF (grdOne2StabF_of_unr hUnr))))

theorem grdOne2a1_of_unr (hUnr : LayerResidueExtensionUnramified) (hPl : LayerResidueUnramifiedOffPlaces) : ResidueFieldLeReducedTower :=
  residueTowerFields_of_funField_of_places (residueCurve_isFunField_of_stable (grdOne2StabF_of_unr hUnr)) residueClosure_isAlgebraic
    layer_residue_galois_prime_power_degree hPl

theorem of_four (hUnr : LayerResidueExtensionUnramified) (hGR : GoodRingResidueExtension)
    (hFH : HurwitzCyclicLayerStep) (hPl : LayerResidueUnramifiedOffPlaces) : RankOneGoodReductionOfPicTorsion :=
  of_open5 (grdOne2StabF_of_unr hUnr) (grdOne2Union_of_unr hUnr hGR) unramifiedLayerHurwitz_holds
    (grdOne2Abv_of_unr hUnr hGR) (grdOne2R4_of_unr hUnr) (grdOne2a1_of_unr hUnr hPl)
    exists_specialization_hom (grdOne2Cusp_of_unr hUnr hFH) reducedSurjectionHasInverse_holds

theorem rankOneGoodReductionOfPicTorsion_of_residue (hUnr : LayerResidueExtensionUnramified) (hGR : GoodRingResidueExtension) (hPl : LayerResidueUnramifiedOffPlaces) :
    RankOneGoodReductionOfPicTorsion :=
  of_four hUnr hGR hurwitzCyclicLayerStep_holds hPl

end G
end PadicSections
