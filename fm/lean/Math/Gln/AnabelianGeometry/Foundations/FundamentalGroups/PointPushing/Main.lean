import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.GenericPointData

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem towerPointPushExists_of_components (hBase : BaseChangeFunctionFieldExists) (hC3 : ConstantReductionRankOne) (hExt : TowerAutomorphismExtension)
    (hBar : ResidueAutomorphismInduced) (hSmoothWhittakerFactorisation : TrivialLiftActsInner) (hCont : LiftActionContinuous) (hGK : GaussRingPreserved)
    (hPt : TowerPlacesOverPoints) (hLim : TowerReductionExists) (hIo : TowerEmbeddingExists) (hSetOf : RankOneOverPlace)
    (hAd : GaloisConjHomeomorphism) (hCompactAbelianCharacterExtension : AutExtendsToAlgClosure) (hSi0 : InvariantValuationExtension)
    (hFrobS : FrobeniusPreservesTower) (hIoStab : GaloisPreservesTowerImage) (hKeepF : LiftPreservesFunctionField)
    (hIner : FrobeniusActionOnInertia) (hMove : LiftMovesCusps) (hRed : CuspReductionOfTowerHyp)
    (hBack : CuspInertiaLiftingOfTowerHyp) (hResOpen : RestrictionOpenSubgroup) (hFC : FrobeniusOnCanonicalGenerator) :
    TowerPointPushExists := by
  intro k L A _ _ _ _ _ l S x z W r Wc hD D e hr eb hdat Q php hF hQ hW phD hph
  letI : Algebra k A := ((algebraMap L A).comp (algebraMap k L)).toAlgebra
  haveI : IsScalarTower k L A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hT := hD.1
  obtain ⟨F, iF, iAF, iLF, hFB⟩ := hBase k L A hT.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1
  letI := iF
  letI := iAF
  letI := iLF
  exact genericLift_gen (AA := AlgebraicClosure F) hC3 hExt hBar hSmoothWhittakerFactorisation hCont hGK hPt hLim hIo hSetOf
    hAd hCompactAbelianCharacterExtension hSi0 hFrobS hIoStab hKeepF hIner hMove hRed hBack hResOpen hFC hFB
    (AlgebraicClosure.isAlgClosed F) (AlgebraicClosure.isAlgebraic F)
    S x z W r Wc hD D e hr eb hdat Q php hF hQ hW phD hph

theorem point_push_of_parts (hAd : GaloisConjHomeomorphism) (hCompactAbelianCharacterExtension : AutExtendsToAlgClosure)
    (hSi0 : InvariantValuationExtension) (hFrobS : FrobeniusPreservesTower) (hIoStab : GaloisPreservesTowerImage)
    (hKeepF : LiftPreservesFunctionField) (hIner : FrobeniusActionOnInertia) (hMove : LiftMovesCusps)
    (hRed : CuspReductionOfTowerHyp) (hBack : CuspInertiaLiftingOfTowerHyp)
    (hResOpen : RestrictionOpenSubgroup) (hFC : FrobeniusOnCanonicalGenerator) : PointPushingImplication :=
  fun hBase hC3 hExt hBar hSmoothWhittakerFactorisation hCont hGK hPt hLim hIo hSetOf =>
    point_push_of_tower_point_push (towerPointPushExists_of_components hBase hC3 hExt hBar hSmoothWhittakerFactorisation hCont hGK hPt hLim hIo hSetOf hAd hCompactAbelianCharacterExtension
      hSi0 hFrobS hIoStab hKeepF hIner hMove hRed hBack hResOpen hFC)

theorem point_push_of_parts_without_tower_hyp (hAd : GaloisConjHomeomorphism) (hCompactAbelianCharacterExtension : AutExtendsToAlgClosure)
    (hSi0 : InvariantValuationExtension) (hFrobS : FrobeniusPreservesTower) (hIoStab : GaloisPreservesTowerImage)
    (hKeepF : LiftPreservesFunctionField) (hIner : FrobeniusActionOnInertia) (hMove : LiftMovesCusps)
    (hRed : CuspInertiaReduction) (hBack : CuspInertiaLifting)
    (hResOpen : RestrictionOpenSubgroup) (hFC : FrobeniusOnCanonicalGenerator) : PointPushingImplication :=
  point_push_of_parts hAd hCompactAbelianCharacterExtension hSi0 hFrobS hIoStab hKeepF hIner hMove (cuspReductionOfTowerHyp_of_cuspInertiaReduction hRed)
    (inertiaCuspFromGenericOfTowerHyp_of_genericPlace hBack) hResOpen hFC

end G
end PadicSections
