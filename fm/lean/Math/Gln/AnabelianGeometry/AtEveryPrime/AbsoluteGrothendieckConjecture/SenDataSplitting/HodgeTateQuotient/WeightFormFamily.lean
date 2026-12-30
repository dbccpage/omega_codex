import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HodgeTateQuotient.WeightFormFamily
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing

namespace AbsoluteGrothendieck.W71.HodgeTateQuotient₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem coeff_eq_zero_of_weight_ne_atEveryPrime (hp : 2 ≤ p) {X ι : Type} [Fintype ι] (a : padicInertiaSubgroup p → X → X)
    {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (x : ι → X → ℂ_[p]) (kx : ι → ℤ)
    (hx : ∀ i, WtA p a H (kx i) (x i)) (hli : LinearIndependent ℂ_[p] x) (μ : ι → ℂ_[p]) (k : ℤ)
    (hf : WtA p a H k (∑ i, μ i • x i)) (i : ι) (hi : kx i ≠ k) : μ i = 0 := by
  refine AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds_atEveryPrime hp H (k - kx i) (μ i) hH (sub_ne_zero.2 (Ne.symm hi)) fun σ hσ => ?_
  have hs := AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra.twisted_action_sum_weightVectors p a H x kx hx σ hσ μ
  have h2 : (fun y => σ⁻¹ • (∑ i, μ i • x i) (a σ y)) = ∑ i, (cyclotomicCharPow p σ k * μ i) • x i := by
    funext y
    rw [hf σ hσ y, CleanQuotientHodgeTate.cl_smul_mul, CleanQuotientHodgeTate.cl_fix_chi, CleanQuotientHodgeTate.cl_inv_smul_smul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have h3 : ∑ i, (σ⁻¹ • μ i * cyclotomicCharPow p σ (kx i) - cyclotomicCharPow p σ k * μ i) • x i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hs, h2, sub_self]
  have h4 := sub_eq_zero.1 (Fintype.linearIndependent_iff.mp hli _ h3 i)
  have h5 : μ i * cyclotomicCharPow p σ (kx i) = cyclotomicCharPow p σ k * σ • μ i := by
    have := congrArg (fun z => σ • z) h4
    simpa only [CleanQuotientHodgeTate.cl_smul_mul, CleanQuotientHodgeTate.cl_fix_chi, CleanQuotientHodgeTate.cl_smul_inv_smul] using this
  calc cyclotomicCharPow p σ (k - kx i) * σ • μ i
      = cyclotomicCharPow p σ (-kx i) * (cyclotomicCharPow p σ k * σ • μ i) := by
        rw [← mul_assoc, FreeProPHodgeTateWeights.chiPow_add, sub_eq_neg_add]
    _ = cyclotomicCharPow p σ (-kx i) * (μ i * cyclotomicCharPow p σ (kx i)) := by rw [h5]
    _ = μ i := by
        rw [mul_comm (μ i), ← mul_assoc, FreeProPHodgeTateWeights.chiPow_add, neg_add_cancel, FreeProPHodgeTateWeights.chiPow_zero,
          one_mul]

end

end AbsoluteGrothendieck.W71.HodgeTateQuotient₂
