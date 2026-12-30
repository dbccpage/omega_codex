import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Theorem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.DerivativeExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Decompletion.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Main

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem existsDifferentiableBasis_holds_atEveryPrime (hp3 : 2 ≤ p) : existsDifferentiableBasisAtEveryPrime p :=
  existsDifferentiableBasis_of_frame_atEveryPrime exists_integral_fixed_basis (decompletionProductFamily_of_two_le_atEveryPrime hp3) frameColumnsInvertible_holds (frameUniformDerivative_of_two_le_atEveryPrime hp3)

theorem tiltCongruentCocyclesDerivatives_of_pieces_atEveryPrime (hCP : CharPNormalCosetFamilyAtEveryPrime) (hT23 : cyclotomicTateSenProjectionAtEveryPrime p)
    (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) (hp3 : 2 ≤ p) {Cb : Type} [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb) : TiltCongruentCocyclesDerivatives p TD :=
  tiltCongruentCocyclesDerivatives_of_differentiableBasis_atEveryPrime hp3 TD hCP hT23 hD0 (existsDifferentiableBasis_holds_atEveryPrime hp3)

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
