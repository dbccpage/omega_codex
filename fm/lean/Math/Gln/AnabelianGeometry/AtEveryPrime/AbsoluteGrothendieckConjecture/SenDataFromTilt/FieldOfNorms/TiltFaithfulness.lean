import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.TiltFaithfulness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.Main

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.T1

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem isFaithfulTiltAction_of_hasSharpApproxModP_atEveryPrime (TP : PreTiltData p Cb) (hp2 : 2 ≤ p) (hP0 : hasSharpApproxModP TP (cyclotomicCharKer p)) :
    isFaithfulTiltAction TP :=
  isFaithfulTiltAction_of_existsSolvableQuotient_atEveryPrime TP hp2 (AbsoluteGrothendieck.SenDataFromTilt.RamificationSolvable.existsSolvableQuotient_holds p) hP0

def tiltDataOfApproxAtEveryPrime (TP : PreTiltData p Cb) (hp2 : 2 ≤ p) (hP0 : hasSharpApproxModP TP (cyclotomicCharKer p)) :
    CyclotomicTiltData p Cb :=
  tiltDataOfFaithful TP (isFaithfulTiltAction_of_hasSharpApproxModP_atEveryPrime TP hp2 hP0)

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
