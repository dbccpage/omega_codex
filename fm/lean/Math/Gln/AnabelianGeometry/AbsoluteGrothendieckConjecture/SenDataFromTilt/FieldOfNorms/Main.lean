import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.StepPrimeToP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.StepIndexP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.PrimeCyclicSteps

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.T1

noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem faithful_of (TP : PreTiltData p Cb) (hp2 : p ≠ 2) (hCh : existsPrimeIndexChain p)
    (hP0 : hasSharpApproxModP TP (cyclotomicCharKer p)) : isFaithfulTiltAction TP :=
  faithful_of_cyclic_chain TP hp2 hCh (kummerIndexApprox_holds TP) (artinSchreierIndexApprox_holds TP) hP0

def tiltDataOfChain (TP : PreTiltData p Cb) (hp2 : p ≠ 2) (hCh : existsPrimeIndexChain p)
    (hP0 : hasSharpApproxModP TP (cyclotomicCharKer p)) : CyclotomicTiltData p Cb :=
  tiltDataOfFaithful TP (faithful_of TP hp2 hCh hP0)

theorem faithful_of_solv (TP : PreTiltData p Cb) (hp2 : p ≠ 2) (hS : existsSolvableQuotient p)
    (hP0 : hasSharpApproxModP TP (cyclotomicCharKer p)) : isFaithfulTiltAction TP :=
  faithful_of TP hp2 (chainC_of_solv hS) hP0

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
