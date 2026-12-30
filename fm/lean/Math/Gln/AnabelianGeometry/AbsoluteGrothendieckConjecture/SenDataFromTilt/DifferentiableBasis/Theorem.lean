import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.FixedIntegralBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.InvertibleColumns
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Decompletion.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.DerivativeExtension

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem existsDifferentiableBasis_holds (hp3 : 3 ≤ p) : existsDifferentiableBasis p :=
  existsDifferentiableBasis_of_frame exists_integral_fixed_basis (decompletionProductFamily_of_three_le hp3) frameColumnsInvertible_holds (frameUniformDerivative_of_three_le hp3)

theorem tiltCongruentCocyclesDerivatives_of_pieces (hCP : CharPNormalCosetFamily) (hT23 : cyclotomicTateSenProjection p)
    (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) (hp3 : 3 ≤ p) {Cb : Type} [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb) : TiltCongruentCocyclesDerivatives p TD :=
  Claim_of_parts hp3 TD hCP hT23 hD0 (existsDifferentiableBasis_holds hp3)

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
