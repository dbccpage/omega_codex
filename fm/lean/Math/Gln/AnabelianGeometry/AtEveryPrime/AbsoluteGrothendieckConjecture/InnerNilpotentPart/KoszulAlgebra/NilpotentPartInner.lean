import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.KoszulAlgebra.NilpotentPartInner
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.KoszulAlgebra.WeightCases
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.KoszulAlgebra.NilpotentPartTensor

namespace AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics

noncomputable section

theorem innerNilpotentAlgebraStep_of_cyclicRelation_atEveryPrime {p : ℕ} [Fact p.Prime] (hBAS : BasicProperties₂AtEveryPrime p) (hsurfaceSubgroups : OpenSubgroupSurfaceQuotientAtEveryPrime p) (hCYC : SenOperatorCyclicRelationAtEveryPrime p) : AlgebraicStepAtEveryPrime p := by
  intro B c T hT hO hg hL
  have hB := hBAS B c T hT ⊤ ⟨inferInstance, isOpen_univ, le_top⟩
  have hS := (hsurfaceSubgroups B c).2 hO
  have hC := hCYC B c T hT hO
  obtain ⟨w, hw, hN⟩ := exists_nilpotentPart_eq_intersectionForm_atEveryPrime hB hS hC (by omega) hL
  obtain ⟨l, hl⟩ := exists_finsuppEval_eq_neg_intersectionForm (taAtEveryPrime c) (tbAtEveryPrime c) w
  have hl' : ∀ φ, pv p l φ = -om p (taAtEveryPrime c) (tbAtEveryPrime c) φ w := hl
  refine ⟨l, fun κ hκ => ?_, fun f hf hk v => ?_⟩
  · rw [hl', (hS.iso 1 (Or.inr rfl)).1 κ (Submodule.subset_span hκ) w hw, neg_zero]
  have hf0 := Submodule.sub_mem (quotientPolynomialFunctions p ⊤ 3) ⟨hf, hk⟩ (ad_const (V := ⊤) (f 1) 2)
  obtain ⟨n, a, b, φ, ψ, h, hb⟩ := ad_split hB le_top hf0.1 hf0.2 (by simp)
  have hm : ∀ i, φ i ∈ HomsKillingCusps p ⊤ ∧ ψ i ∈ HomsKillingCusps p ⊤ := fun i => ⟨(hB.sub _).2 _ (h i).2.2.1, (hB.sub _).2 _ (h i).2.2.2⟩
  choose g hg using fun i => hC.2.1 1 ![φ i] ![ψ i] fun _ => by simpa using hm i
  obtain ⟨h0, m0, h1, m1, e⟩ := exists_weight_decomp_of_additive hB hC.1 ((polynomialFunctionSubmodule p ⊤ 3).sub_mem hb.1
    (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => (hg i).1)) (fun u v => by
      have x := hb.2.2 u v
      have y : ∀ i, φ i u * ψ i v = g i (u * v) - g i u - g i v := fun i => by simpa using ((hg i).2.2 u v).symm
      simp only [Pi.sub_apply, Finset.sum_apply, y, Finset.sum_sub_distrib] at x ⊢
      linear_combination x)
  have z := pp_three_sub_adl_apply hB l 0 (Submodule.zero_mem _) m1 (fun u => by
    rw [sub_adjointDualOperator_apply_eq_weightOne hB l (mem_polynomialFunctions_three_of_eq_add_weights hB m0 m1 e) m0 m1 e u]; simp) v
  have k := fun i => fallingFactorialOperator_sub_adjoint_three_apply_atEveryPrime hB hS hC hw hN hl' (h i).1 (h i).2.1 (h i).2.2.1 (h i).2.2.2 (hg i) v
  have s := hS.nec n φ ψ _ hm hb hf0.2
  have t : PP (T - adjointDualOperator p (l.mapDomain Subtype.val)) 3 (fun _ => f 1) = 0 := by
    rw [fallingFactorialOperator_three_apply, sub_adjointDualOperator_const hB]; simp
  rw [map_sub, map_sub, map_sum, t] at z
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply, k, ← Finset.sum_mul, Finset.sum_neg_distrib, s] at z
  linear_combination z

end

end AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
