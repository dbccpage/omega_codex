import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AdjointOperator.GoodPairs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.Basic

namespace AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F]
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {T : Module.End ℂ_[p] (F → ℂ_[p])}

theorem mem_polynomialFunctions_three_of_eq_add_weights (hB : Bas p ρ T ⊤) {f : F → ℂ_[p]} {φ0 φ1 : (⊤ : Subgroup F) → ℂ_[p]} (h0 : φ0 ∈ WeightHomSpan p ρ ⊤ 0)
    (h1 : φ1 ∈ WeightHomSpan p ρ ⊤ 1) (e : ∀ v : (⊤ : Subgroup F), f v = φ0 v + φ1 v) : f ∈ quotientPolynomialFunctions p ⊤ 3 := by
  have : f = xt p ⊤ 1 φ0 + xt p ⊤ 1 φ1 := funext fun y => by
    have a := extendByZero_coe_apply φ0 ⟨y, Subgroup.mem_top y⟩
    have b := extendByZero_coe_apply φ1 ⟨y, Subgroup.mem_top y⟩
    rw [Pi.add_apply, a, b]
    exact e ⟨y, Subgroup.mem_top y⟩
  rw [this]
  exact Submodule.add_mem _ (extendByZero_mem_quotientPolynomialFunctions hB ((hB.sub 0).2 _ h0)) (extendByZero_mem_quotientPolynomialFunctions hB ((hB.sub 1).2 _ h1))

theorem pp_three_sub_adl_apply (hB : Bas p ρ T ⊤) (l : (⊤ : Subgroup F) →₀ ℂ_[p]) (k : ℂ_[p]) {f : F → ℂ_[p]}
    {φ0 φ1 : (⊤ : Subgroup F) → ℂ_[p]} (h0 : φ0 ∈ WeightHomSpan p ρ ⊤ 0) (h1 : φ1 ∈ WeightHomSpan p ρ ⊤ 1)
    (e : ∀ v : (⊤ : Subgroup F), (T - adjointDualOperator p (l.mapDomain Subtype.val)) f v - k * f v = φ0 v + φ1 v)
    (v : (⊤ : Subgroup F)) : PP (T - adjointDualOperator p (l.mapDomain Subtype.val)) 3 f v =
      (k - 2) * φ1 v + (k - 1) * (k - 2) * (φ0 v + φ1 v + k * f v) := by
  have e1 : ∀ v : (⊤ : Subgroup F), ((T - adjointDualOperator p (l.mapDomain Subtype.val)) f - k • f) v = φ0 v + φ1 v := e
  have r2 := sub_adjointDualOperator_apply_eq_weightOne hB l (mem_polynomialFunctions_three_of_eq_add_weights hB h0 h1 e1) h0 h1 e1
  have e2 : ∀ v : (⊤ : Subgroup F), (T - adjointDualOperator p (l.mapDomain Subtype.val))
      ((T - adjointDualOperator p (l.mapDomain Subtype.val)) f - k • f) v = (0 : (⊤ : Subgroup F) → ℂ_[p]) v + φ1 v :=
    fun u => by rw [r2 u]; simp
  have r3 := sub_adjointDualOperator_apply_eq_weightOne hB l (mem_polynomialFunctions_three_of_eq_add_weights hB (Submodule.zero_mem _) h1 e2) (Submodule.zero_mem _) h1 e2 v
  have r2v := r2 v
  have ev := e v
  rw [fallingFactorialOperator_three_apply]
  generalize T - adjointDualOperator p (l.mapDomain Subtype.val) = D at r3 r2v ev ⊢
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at r3 r2v ⊢
  linear_combination r3 + (k - 3) * r2v + (k - 1) * (k - 2) * ev

theorem exists_weight_decomp_of_additive (hB : Bas p ρ T ⊤) (hall : ∀ φ : (⊤ : Subgroup F) → ℂ_[p], isContinuousHomToCp p ⊤ φ → φ ∈ HomsKillingCusps p ⊤)
    {f : F → ℂ_[p]} (hf : f ∈ Pol p ⊤ 3) (h : ∀ u v : (⊤ : Subgroup F), f (u * v) = f u + f v) :
    ∃ φ0 ∈ WeightHomSpan p ρ ⊤ 0, ∃ φ1 ∈ WeightHomSpan p ρ ⊤ 1, ∀ v : (⊤ : Subgroup F), f v = φ0 v + φ1 v := by
  obtain ⟨φ0, h0, φ1, h1, e⟩ := hB.dec _ (hall (fun v => f v) ⟨hf.1.comp continuous_subtype_val, h⟩)
  exact ⟨φ0, h0, φ1, h1, fun v => congrFun e v⟩

theorem exists_weight_decomp_derivative_sub (hB : Bas p ρ T ⊤) (hall : ∀ φ : (⊤ : Subgroup F) → ℂ_[p], isContinuousHomToCp p ⊤ φ → φ ∈ HomsKillingCusps p ⊤)
    (a b : ℤ) {φ ψ : (⊤ : Subgroup F) → ℂ_[p]} (hφ : φ ∈ WeightHomSpan p ρ ⊤ a) (hψ : ψ ∈ WeightHomSpan p ρ ⊤ b) {f : F → ℂ_[p]}
    (h : HasBilinearPart p ⊤ ![φ] ![ψ] f) :
    ∃ n0 ∈ WeightHomSpan p ρ ⊤ 0, ∃ n1 ∈ WeightHomSpan p ρ ⊤ 1, ∀ v : (⊤ : Subgroup F), T f v - (a + b) * f v = n0 v + n1 v := by
  obtain ⟨φ0, h0, φ1, h1, e⟩ := hB.dec _ (hall _ (hB.hom a b 1 _ _ f (by simpa using hφ) (by simpa using hψ) h))
  exact ⟨φ0, h0, φ1, h1, fun v => congrFun e v⟩

theorem nilpotentPart_eq_weightOne_part (hB : Bas p ρ T ⊤) {f : F → ℂ_[p]} {n0 n1 : (⊤ : Subgroup F) → ℂ_[p]} (h0 : n0 ∈ WeightHomSpan p ρ ⊤ 0)
    (h1 : n1 ∈ WeightHomSpan p ρ ⊤ 1) (e : ∀ v : (⊤ : Subgroup F), T f v - f v = n0 v + n1 v) (v : (⊤ : Subgroup F)) :
    NN p T f v = n1 v :=
  ad_Thom hB (f := T f - f) (mem_polynomialFunctions_three_of_eq_add_weights hB h0 h1 e) h0 h1 e v

theorem nilpotentPart_eq_of_hasBilinearPart (hB : Bas p ρ T ⊤) (hall : ∀ φ : (⊤ : Subgroup F) → ℂ_[p], isContinuousHomToCp p ⊤ φ → φ ∈ HomsKillingCusps p ⊤)
    {n : ℕ} {φ ψ : Fin n → (⊤ : Subgroup F) → ℂ_[p]} {f f' : F → ℂ_[p]} (h : HasBilinearPart p ⊤ φ ψ f) (h' : HasBilinearPart p ⊤ φ ψ f')
    (v : (⊤ : Subgroup F)) : NN p T f v = NN p T f' v := by
  obtain ⟨h0, m0, h1, m1, e⟩ := exists_weight_decomp_of_additive hB hall ((polynomialFunctionSubmodule p ⊤ 3).sub_mem h.1 h'.1) (fun u v => by
    simp only [Pi.sub_apply]
    linear_combination h.2.2 u v - h'.2.2 u v)
  have a := ad_Thom hB (mem_polynomialFunctions_three_of_eq_add_weights hB m0 m1 e) m0 m1 e
  have b := nilpotentPart_eq_weightOne_part hB (f := f - f') (Submodule.neg_mem _ m0) (Submodule.zero_mem _) (fun u => by
    rw [a u, e u]; simp) v
  simp only [NN, map_sub, Pi.sub_apply, Pi.zero_apply] at b ⊢
  linear_combination b

end
end AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
