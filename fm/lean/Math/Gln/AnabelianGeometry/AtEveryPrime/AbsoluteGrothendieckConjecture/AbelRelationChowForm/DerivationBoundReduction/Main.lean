import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBoundReduction.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.KummerStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBoundReduction.OneStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBoundReduction.Orbits


namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Xr
open AbsoluteGrothendieck.L0
variable {p : ℕ} [Fact p.Prime]

theorem etaComponentsExtensionBound_of_reductions_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hDU : DerivationAgreementNormBound p) : OldEtaComponentsExtensionBound p :=
  etaComponentsExtensionBound_of_singleField_atEveryPrime hC (singleFieldEtaBound_of_kummer_and_simple_atEveryPrime hC hG hDU (fun hp => X2.norm_derivation_le_simple_extension hp) (X2.norm_logDerivation_le_kummer_step_atEveryPrime hC hG hDU))

end AbsoluteGrothendieck.PointsSpecialisationsForms.Xr
