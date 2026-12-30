import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.WeightVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem weight_zero_coeff_eq_zero_of_weight_one_atEveryPrime (hT : TateTwistNoInvariantsAtEveryPrime p) (hp : 2 ≤ p) {X : Type} (a : padicInertiaSubgroup p → X → X)
    {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {m : ℕ} (x : Fin m → X → ℂ_[p])
    (k : Fin m → ℤ) (hx : ∀ i, WtA p a H (k i) (x i))
    (hli : LinearIndependent ℂ_[p] x) (c : Fin m → ℂ_[p]) (hφ : WtA p a H 1 (∑ i, c i • x i))
    (i : Fin m) (hi : k i = 0) : c i = 0 := by
  refine hT hp H 1 (c i) hH one_ne_zero fun σ hσ => ?_
  have h := cl_wt_key p a x k hx hli c hφ σ hσ i
  rw [hi, cl_chi_zero, mul_one] at h
  have h2 : σ • (σ⁻¹ • c i) = σ • (cyclotomicCharPow p σ 1 * c i) := by rw [h]
  rw [cl_smul_inv_smul, cl_smul_mul, cl_fix_chi] at h2
  exact h2.symm

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
