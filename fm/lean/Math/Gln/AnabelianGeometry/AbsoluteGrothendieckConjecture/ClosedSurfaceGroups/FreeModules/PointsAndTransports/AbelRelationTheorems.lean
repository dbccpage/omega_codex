import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.GaussFieldTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.EtaBound

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
variable (p : ℕ) [Fact p.Prime]

theorem etaComponentsExtensionBound_of_inputs (hC : InC p) (hG : GaussFieldCocycleHypotheses p) : OldEtaComponentsExtensionBound p := Xr.etaComponentsExtensionBound_of_derivations hC hG (derivationAgreementNormBound_holds p)
theorem etaComponentsGrowthBound_of_step (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hS : StepProperties p) : OldEtaComponentsGrowthBound p := Xr.etaComponentsGrowthBound_of_extensionBound hC hS (etaComponentsExtensionBound_of_inputs p hC hG)
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms
end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
variable (p : ℕ) [Fact p.Prime]

theorem w75_InC : InC p := ⟨W71.freeModule_existence p, W71.etaExistsUnique_holds₂ p, W71.etaEmbeddingNaturality_holds p, W71.etaBoundByIndex_holds p, W71.discFunctionProperties_holds₃ p, W71.functionsDirectSumDecomposition_holds p,
  W71.restrictionToSigmaRingHom_holds p, W71.freeModule_classesOfPoint p⟩
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms
end
