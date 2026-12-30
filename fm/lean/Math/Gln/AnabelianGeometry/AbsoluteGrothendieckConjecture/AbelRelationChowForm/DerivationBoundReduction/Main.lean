import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBoundReduction.OneStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.SimpleExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.KummerStep

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Xr
open AbsoluteGrothendieck.L0
variable {p : ℕ} [Fact p.Prime]

theorem etaComponentsExtensionBound_of_reductions (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hDU : DerivationAgreementNormBound p) : OldEtaComponentsExtensionBound p :=
  etaComponentsExtensionBound_of_singleField hC (singleFieldEtaBound_of_kummer_and_simple hC hG hDU (fun hp => X2.norm_derivation_le_simple_extension hp) (X2.norm_logDerivation_le_kummer_step hC hG hDU))
end AbsoluteGrothendieck.PointsSpecialisationsForms.Xr
