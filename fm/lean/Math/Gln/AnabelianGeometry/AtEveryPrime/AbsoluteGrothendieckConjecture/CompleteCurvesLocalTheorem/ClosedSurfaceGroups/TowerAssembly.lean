import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerAssembly
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Visibility.EtaClosed
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Visibility.PairsFixingClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Visibility.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.ChowForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FixedWeightOneVectors.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem surfaceWeightOneVector_holds_atEveryPrime : SurfaceWeightOneVectorAtEveryPrime p := Hi.hc_main_atEveryPrime
variable {p}

theorem inC_of_classHypotheses₂_atEveryPrime (h : ClassHypotheses₂AtEveryPrime p) : PointsSpecialisationsForms.InCAtEveryPrime p :=
  ⟨h.ex, etaExistsUnique_holds₂ p, etaEmbeddingNaturality_holds p, etaBoundByIndex_holds p, discFunctionProperties_holds₃ p, functionsDirectSumDecomposition_holds p, restrictionToSigmaRingHom_holds p, h.cl⟩

theorem closedFormWeightSeparation_of_classHypotheses₂_atEveryPrime (h : ClassHypotheses₂AtEveryPrime p) : W80.ClosedFormWeightSeparationAtEveryPrime p := W80.Clo.gaussPointClosednessProperty_holds_atEveryPrime p h.ex (etaExistsUnique_holds₂ p) h.cl

theorem top_Vis_atEveryPrime (h : ClassHypotheses₂AtEveryPrime p) (hR : LevelEtaRankOneAtEveryPrime p) (hI : W80.I_Cut_atEveryPrime p) : W80.EveryPointVisibleAtEveryPrime p :=
  W80.V.gaussPointVisibilityProperty_holds_atEveryPrime p h.ex (etaExistsUnique_holds₂ p) h.cl hR h.step
    (W80.Clo.gaussPointAuxiliaryProperty_holds₂_atEveryPrime p h.ex (etaExistsUnique_holds₂ p) h.cl (etaBoundByIndex_holds p) (denseArithmeticFormsExist_holds p))
    (W80.Ps.ps_main_atEveryPrime p h.ex h.cl h.tr h.pair h.step) hI (closedFormWeightSeparation_of_classHypotheses₂_atEveryPrime h)
    (W80.Clo.gaussPointSecondAuxiliaryProperty_holds_atEveryPrime p h.cl hR (closedFormWeightSeparation_of_classHypotheses₂_atEveryPrime h) (AbsoluteGrothendieck.W80.isometryFixesDerivationKernel_holds_atEveryPrime p))

theorem abelRelationAnyGenus_of_abelRelation₄_atEveryPrime (h : ClassHypotheses₂AtEveryPrime p) (hR : LevelEtaRankOneAtEveryPrime p) (h0 : AbelRelationAtEveryPrime p) : AnyGenusAbelChow.AbelRelationAnyGenusAtEveryPrime p :=
  LevelTower.AbelRelationFiniteExtension.abelRelationAnyGenus_of_abelRelation₃_atEveryPrime (inC_of_classHypotheses₂_atEveryPrime h) (AbsoluteGrothendieck.PointsSpecialisationsForms.gaussFieldCocycleHypotheses_holds_atEveryPrime p) hR h0

theorem chowFormAnyGenus_of_abelRelation₄_atEveryPrime (h : ClassHypotheses₂AtEveryPrime p) (hR : LevelEtaRankOneAtEveryPrime p) (h0 : AbelRelationAtEveryPrime p) : AnyGenusAbelChow.ChowFormAnyGenusAtEveryPrime p :=
  LevelTower.AbelRelationFiniteExtension.chowFormAnyGenus_of_abelRelation₃_atEveryPrime (inC_of_classHypotheses₂_atEveryPrime h) (AbsoluteGrothendieck.PointsSpecialisationsForms.gaussFieldCocycleHypotheses_holds_atEveryPrime p) hR h0

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
