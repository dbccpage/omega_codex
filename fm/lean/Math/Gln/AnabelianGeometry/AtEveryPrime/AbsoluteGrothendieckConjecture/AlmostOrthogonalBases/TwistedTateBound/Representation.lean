import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TwistedTateBound.Representation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.IntegralMatrixIdentity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TwistedTateBound.OpenSubgroup

namespace AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.TA Filter Topology

noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem tateBoundTrivialRepCyclotomicPow_thm_atEveryPrime (hp3 : 2 ≤ p) {i : ℕ} (hi : 1 ≤ i) : tateBoundTrivialRepCyclotomicPow (p := p) i := by
  intro H' hH'
  obtain ⟨cT, hcT⟩ := tate_bound_cyclotomic_pow_openSubgroup_atEveryPrime hp3 hi H' hH'
  refine ⟨cT, fun ν o ε hε => hcT ν o ε fun σ hσ hχ => ?_⟩
  have h := hε σ hσ hχ
  unfold cyclotomicTwistAction at h
  rwa [rankOneBaseCp_iota_eq_padicIntToCp, padicIntToCp_pow] at h

theorem tateBoundTwisted_holds_atEveryPrime (hp3 : 2 ≤ p) {i : ℕ} (hi : 1 ≤ i) : tateBoundTwisted (p := p) i :=
  tateBoundTwisted_of_tateBoundTrivialRep (tateBoundTrivialRepCyclotomicPow_thm_atEveryPrime hp3 hi) (indicatorSumIdentity_of_integralMatrix (integralMatrixIndicatorIdentity_of_two_le_atEveryPrime hp3))

end

end AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound
