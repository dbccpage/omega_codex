import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.T1

noncomputable section
attribute [-instance] UniformSpace.Completion.instSMul
variable (p : ℕ) [Fact p.Prime]

section Tilt
variable {p}
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def artinSchreierIndexApproxAtEveryPrime (TP : PreTiltData p Cb) : Prop :=
  2 ≤ p → ∀ (H H' : Subgroup (baseGaloisGroup p)) (σ : baseGaloisGroup p),
    H ≤ cyclotomicCharKer p → isCyclicQuotientBy p H H' σ p →
    (∃ y : ℂ_[p], isFixedBySubgroup p H' y ∧ σ • y ≠ y) → hasSharpApproxModP TP H → faithfulAndSharpApprox TP H H'

def faithfulOfCyclicChainAtEveryPrime (TP : PreTiltData p Cb) : Prop :=
  2 ≤ p → existsPrimeIndexChain p → kummerIndexApprox TP → artinSchreierIndexApproxAtEveryPrime TP →
    hasSharpApproxModP TP (cyclotomicCharKer p) → isFaithfulTiltAction TP

end Tilt

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
