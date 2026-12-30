import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.Main02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.DeterminantData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseConclusion.ConclusionAtPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseConclusion.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.CurveSpecialisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.LinearFormsSpecialization.ProductSpecialization
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.LinearFormsSpecialization.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBoundReduction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBoundReduction.IndexInduction

namespace AbsoluteGrothendieck.PointsSpecialisationsForms
open AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem derivationAgreementNormBound_holds : DerivationAgreementNormBound p := EigensectionDeterminant.derivationUniqueness_holds
theorem curveSpecialisationProperties_holds₂ : CurveSpecialisationProperties p := ChowForm.curveSpecialisationProperties_holds
theorem linearProductSpecializes_holds : LinearProductSpecializes p := Pl.linearProductSpecializes_holds₂ p
theorem implicitDifferentialTrdegOne₂ : ImplicitDifferentialTrdegOne p := Pl.implicitDifferentialTrdegOne_holds p
theorem chowFormExistence_holds : ChowFormExistence p := ChowForm.chowFormExistence_of_specialisation (curveSpecialisationProperties_holds₂ p) (linearProductSpecializes_holds p)
theorem senTraceEqDetWeight₂ : SenTraceEqDetWeight p := GenusZeroDeterminant.senTraceEqDetWeight_holds
theorem determinantData_of_gaussFieldCocycle (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hW : GenusZeroWeightNorm p) : GenusZeroDataExistence p := GenusZeroDeterminant.determinantData_of_senTraceEqDetWeight hC hG hW (senTraceEqDetWeight₂ p)
theorem formalPart_of_gaussFieldCocycle (hC : InC p) (hG : GaussFieldCocycleHypotheses p) : AbelRelationFormalPart p := FormalCoordinates₂.formalPart_of_gaussFieldCocycleHypotheses hC hG
theorem determinant_reduction_of_gaussFieldCocycle (hC : InC p) (hG : GaussFieldCocycleHypotheses p) : EigensectionDeterminantLimit p := EigensectionDeterminant.eigensection_det_of_inputs hC hG (derivationAgreementNormBound_holds p)
theorem levelsExist_of_levelEtaRankOne (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hR : LevelEtaRankOne p) : LevelProperties p :=
  Lv.levelsExist_of_visiblePointsOnCurve hC hG hR (derivationAgreementNormBound_holds p) fun _ M z _ hL hA XX hXX hab =>
    Lr.visiblePointsOnCurve_of_level_of_reps hC M z hL hA XX hXX (Lr.abelConverse_conclusion_of_abelConverseData z XX hXX hab)
theorem abelRelationGenusZero_of_gaussFieldCocycle (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hR : LevelEtaRankOne p) (hW : GenusZeroWeightNorm p) : AbelRelationGenusZero p :=
  Tp.abelRelationGenusZero_of_levelsExist hC hG (determinantData_of_gaussFieldCocycle p hC hG hW) (formalPart_of_gaussFieldCocycle p hC hG) (determinant_reduction_of_gaussFieldCocycle p hC hG) (levelsExist_of_levelEtaRankOne p hC hG hR) (chowFormExistence_holds p) (implicitDifferentialTrdegOne₂ p)
theorem chowFormGenusZero_of_gaussFieldCocycle (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hR : LevelEtaRankOne p) (hW : GenusZeroWeightNorm p) : ChowFormGenusZero p :=
  Tp.chowFormGenusZero_of_levelsExist hC hG (determinantData_of_gaussFieldCocycle p hC hG hW) (formalPart_of_gaussFieldCocycle p hC hG) (determinant_reduction_of_gaussFieldCocycle p hC hG) (levelsExist_of_levelEtaRankOne p hC hG hR) (chowFormExistence_holds p)
theorem etaComponentsExtensionBound_of_gaussFieldCocycle (hC : InC p) (hG : GaussFieldCocycleHypotheses p) : OldEtaComponentsExtensionBound p := Xr.etaComponentsExtensionBound_of_reductions hC hG (derivationAgreementNormBound_holds p)
theorem etaComponentsGrowthBound_of_gaussFieldCocycle (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hS : StepProperties p) : OldEtaComponentsGrowthBound p := Xr.etaComponentsGrowthBound_of_extensionBound₃ hC hS (etaComponentsExtensionBound_of_gaussFieldCocycle p hC hG)
end AbsoluteGrothendieck.PointsSpecialisationsForms
