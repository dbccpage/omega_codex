import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.StepIndexP
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.FaithfulnessFromChain

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.T1

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem isFaithfulTiltAction_of_existsPrimeIndexChain_atEveryPrime (TP : PreTiltData p Cb) (hp2 : 2 ≤ p) (hCh : existsPrimeIndexChain p)
    (hP0 : hasSharpApproxModP TP (cyclotomicCharKer p)) : isFaithfulTiltAction TP :=
  faithful_of_cyclic_chain_atEveryPrime TP hp2 hCh (kummerIndexApprox_holds TP) (artinSchreierIndexApprox_holds_atEveryPrime TP) hP0

theorem isFaithfulTiltAction_of_existsSolvableQuotient_atEveryPrime (TP : PreTiltData p Cb) (hp2 : 2 ≤ p) (hS : existsSolvableQuotient p)
    (hP0 : hasSharpApproxModP TP (cyclotomicCharKer p)) : isFaithfulTiltAction TP :=
  isFaithfulTiltAction_of_existsPrimeIndexChain_atEveryPrime TP hp2 (chainC_of_solv hS) hP0

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
