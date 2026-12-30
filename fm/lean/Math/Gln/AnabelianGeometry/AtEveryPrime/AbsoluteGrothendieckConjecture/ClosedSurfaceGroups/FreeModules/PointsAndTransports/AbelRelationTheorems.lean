import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.AbelRelationTheorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.GaussFieldTheorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.EtaBound

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
variable (p : ℕ) [Fact p.Prime]

theorem etaComponentsExtensionBound_of_inputs_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) : OldEtaComponentsExtensionBound p := Xr.etaComponentsExtensionBound_of_derivations_atEveryPrime hC hG (derivationAgreementNormBound_holds p)

theorem etaComponentsGrowthBound_of_step_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hS : StepPropertiesAtEveryPrime p) : OldEtaComponentsGrowthBoundAtEveryPrime p := Xr.etaComponentsGrowthBound_of_extensionBound_atEveryPrime hC hS (etaComponentsExtensionBound_of_inputs_atEveryPrime p hC hG)

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
variable (p : ℕ) [Fact p.Prime]

theorem w75_InC_atEveryPrime : InCAtEveryPrime p := ⟨W71.freeModule_existence_atEveryPrime p, W71.etaExistsUnique_holds₂ p, W71.etaEmbeddingNaturality_holds p, W71.etaBoundByIndex_holds p, W71.discFunctionProperties_holds₃ p, W71.functionsDirectSumDecomposition_holds p,
  W71.restrictionToSigmaRingHom_holds p, W71.freeModule_classesOfPoint_atEveryPrime p⟩

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms

end
