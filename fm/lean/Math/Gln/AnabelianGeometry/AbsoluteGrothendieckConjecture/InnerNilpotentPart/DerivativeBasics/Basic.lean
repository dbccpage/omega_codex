import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.HomomorphismWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.Differences

namespace AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

theorem hasBilinearPart_derivative_of_weights (hC : FirstOrderJetsCompleteCurves.Ctx p ρ) (hT : IsSen p (ac p ρ) T) (hV : V.Normal) (hVo : IsOpen (V : Set F))
    {n : ℕ} {a b : Fin n → ℤ} {φ ψ : Fin n → V → ℂ_[p]} {f : F → ℂ_[p]} (ha : ∀ i, φ i ∈ WeightHomSpan p ρ V (a i))
    (hb : ∀ i, ψ i ∈ WeightHomSpan p ρ V (b i)) (h : HasBilinearPart p V φ ψ f) :
    HasBilinearPart p V (fun i => ((a i + b i : ℤ) : ℂ_[p]) • φ i) ψ (T f) := by
  obtain ⟨hF, hP, h1⟩ := (U.poly_difference_finite_dim p H0 F ρ hC T hT V hV hVo 3).1 f h.1
  obtain ⟨K, hKo, hK⟩ := exists_open_subgroup_stabilizing hC hVo
  refine ⟨hP, h1 h.2.1, fun u v => ?_⟩
  rw [derivative_leibniz_on_stable_sets hC.1.1 hT (· * ·) (fun σ y z => (inertiaAction_map_mul σ y z).symm) hKo hK hK
    (a := fun i => xt p V 1 (φ i)) (g := fun i => xt p V 1 (ψ i))
    (fun i => xt_one_mem_fn_of_isHom hC hT hV hVo (ew_le_homSubmodule _ (ha i)).1) (fun i => xt_one_mem_fn_of_isHom hC hT hV hVo (ew_le_homSubmodule _ (hb i)).1) hF hF hF
    (fun y hy z hz => (h.2.2 ⟨y, hy⟩ ⟨z, hz⟩).trans (Finset.sum_congr rfl fun i _ => by
      rw [← xt_one_apply_coe (φ i), ← xt_one_apply_coe (ψ i)])) u u.2 v v.2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [senOperator_xt_one_of_mem_ew hC hT hV hVo (ha i), senOperator_xt_one_of_mem_ew hC hT hV hVo (hb i)]
  simp only [Pi.smul_apply, xt_one_apply_coe, smul_eq_mul]
  push_cast
  ring

theorem exists_hasBilinearPart_homsKillingCusps (hC : FirstOrderJetsCompleteCurves.Ctx p ρ) (hV : V.Normal) (hVo : IsOpen (V : Set F)) {f : F → ℂ_[p]} (hf : f ∈ Pol p V 3)
    (h1 : f 1 = 0) (hk : FactorsThroughCuspQuotient f) :
    ∃ (n : ℕ) (φ ψ : Fin n → V → ℂ_[p]), (∀ i, φ i ∈ HomsKillingCusps p V ∧ ψ i ∈ HomsKillingCusps p V) ∧ HasBilinearPart p V φ ψ f := by
  have := finiteDimensional_homsKillingCuspsSubmodule hC hV hVo
  have h3 : ∀ a b c : V, f (a * b * c) - f (a * b) - f (a * c) - f (b * c) + f a + f b + f c = 0 := fun a b c => by
    have := hf.2 [a, b, c] (by simp) rfl 1
    simp only [dif, mul_one, h1] at this
    rw [mul_assoc]
    linear_combination this
  have hN : ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup F), f r = 0 := fun r hr => by rw [← one_mul r, hk 1 r hr, h1]
  have hc := hf.1
  have m1 : ∀ v : V, (fun u : V => f (u * v) - f u - f v) ∈ homsKillingCuspsSubmodule p V := fun v =>
    ⟨⟨by fun_prop, fun u u' => by push_cast; linear_combination h3 u u' v⟩, fun r hr => by
      have := hk v ((v : F)⁻¹ * r * v) (by simpa using ClosedNormalSubgroupData.nrm.conj_mem (r : F) hr (v : F)⁻¹)
      simp only [mul_assoc, mul_inv_cancel_left] at this
      beta_reduce
      rw [this, hN r hr]; ring⟩
  have m2 : ∀ u : V, (fun v : V => f (u * v) - f u - f v) ∈ homsKillingCuspsSubmodule p V := fun u =>
    ⟨⟨by fun_prop, fun v v' => by push_cast; rw [← mul_assoc]; linear_combination h3 u v v'⟩, fun r hr => by
      beta_reduce
      rw [hk u r hr, hN r hr]; ring⟩
  let B := Module.finBasis ℂ_[p] (homsKillingCuspsSubmodule p V)
  refine ⟨_, fun i => B i, fun i v => B.coord i ⟨_, m1 v⟩, fun i => ⟨(B i).2,
    CrossedHomomorphisms.linear_comp_mem_of_pointwise_mem (W := homsKillingCuspsSubmodule p V) (homsKillingCuspsSubmodule p V) (fun v => ⟨_, m1 v⟩) m2 (B.coord i)⟩, hf, h1, fun u v => ?_⟩
  exact (CrossedHomomorphisms.linearMap_apply_eq_sum_coord_mul B (homsKillingCuspsSubmodule p V).subtype ⟨_, m1 v⟩ u).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)

def polynomialFunctionSubmodule (p : ℕ) [Fact p.Prime] (V : Subgroup F) (j : ℕ) : Submodule ℂ_[p] (F → ℂ_[p]) where
  carrier := Pol p V j
  add_mem' := by
    rintro f g ⟨f1, f2⟩ ⟨g1, g2⟩
    refine ⟨f1.add g1, fun l hl hn y => ?_⟩
    have := SenOperatorTraceBound.MagnusExpansion₂.dif_fun_add l (fun z => f (z * y)) (fun z => g (z * y))
    rwa [f2 l hl hn y, g2 l hl hn y, add_zero] at this
  zero_mem' := ⟨continuous_const, fun l _ _ _ => SenOperatorTraceBound.MagnusExpansion₂.dif_fun_zero l⟩
  smul_mem' := by
    rintro c f ⟨f1, f2⟩
    refine ⟨f1.const_smul c, fun l hl hn y => ?_⟩
    have := SenOperatorTraceBound.MagnusExpansion₂.dif_const_mul c l (fun z => f (z * y))
    rwa [f2 l hl hn y, mul_zero] at this

theorem extendByZero_mul_mem_polynomial_three (hV : V.Normal) (hVo : IsOpen (V : Set F)) {φ ψ : V → ℂ_[p]} (hφ : isContinuousHomToCp p V φ)
    (hψ : isContinuousHomToCp p V ψ) : xt p V 1 φ * xt p V 1 ψ ∈ Pol p V 3 := by
  have a := WeightFrameBasis.extendByZero_hom_mem_Pol_two p hVo φ hφ
  have b := WeightFrameBasis.extendByZero_hom_mem_Pol_two p hVo ψ hψ
  have o := polynomial_subset_polynomial_succ hV 1 (OrderOneCase.mem_Pol_one_of_left_invariant p V _ (OrderOneCase.extendByZero_one_mul_left p V 1) (OrderOneCase.tgt_cont p V hVo _ (OrderOneCase.extendByZero_one_mul_left p V 1)))
  refine mem_polynomial_succ_of_differences (a.1.mul b.1) fun v hv => ?_
  have := (polynomialFunctionSubmodule p V 2).add_mem ((polynomialFunctionSubmodule p V 2).add_mem ((polynomialFunctionSubmodule p V 2).smul_mem (φ ⟨v, hv⟩ * ψ ⟨v, hv⟩) o)
    ((polynomialFunctionSubmodule p V 2).smul_mem (φ ⟨v, hv⟩) b)) ((polynomialFunctionSubmodule p V 2).smul_mem (ψ ⟨v, hv⟩) a)
  convert (show _ ∈ Pol p V 2 from this) using 1
  funext z
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [OrderOneCase.extendByZero_hom_apply_mul p V φ hφ 1 ⟨v, hv⟩ z, OrderOneCase.extendByZero_hom_apply_mul p V ψ hψ 1 ⟨v, hv⟩ z]
  simp only [xt, Pi.one_apply]
  split_ifs <;> ring

theorem derivative_basic_properties_of_openNormal (hC : FirstOrderJetsCompleteCurves.Ctx p ρ) (hT : IsSen p (ac p ρ) T)
    (hρ : ∀ σ : H0, ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup F), ρ σ r ∈ (ClosedNormalSubgroupData.N : Subgroup F)) (hV : V.Normal)
    (hVo : IsOpen (V : Set F)) (hN : (ClosedNormalSubgroupData.N : Subgroup F) ≤ V) : Bas p ρ T V where
  sub k := by
    have := finiteDimensional_homsKillingCuspsSubmodule hC hV hVo
    exact ⟨Submodule.finiteDimensional_of_le (ew_le_homSubmodule k), fun φ hφ => ew_le_homSubmodule k hφ⟩
  dec φ hφ := exists_weight_decomp_of_mem_homsKillingCusps hC hV hVo hφ
  ext φ hφ := ⟨WeightFrameBasis.extendByZero_hom_mem_Pol_two p hVo φ hφ.1, kil_xt_one_of_mem_hm hN hφ⟩
  mono := polynomial_subset_polynomial_succ hV
  st j f hf := by
    obtain ⟨hF, hP, h1⟩ := (U.poly_difference_finite_dim p H0 F ρ hC T hT V hV hVo j).1 f hf
    exact ⟨hP, h1, CuspsJetsWeights.kil_senOperator_apply hC.1.1 hρ hT hF⟩
  loc j V' hV' f hf h0 := by
    obtain ⟨K, hKo, hK⟩ := exists_open_subgroup_stabilizing hC hV'
    exact derivative_eq_zero_on_stable_set hC.1.1 hT (finiteFunction_of_mem_polynomial hC hT hV hVo hf) hKo hK h0
  one v := by rw [U.killsQuotientFunctions_holds p H0 F ρ hC T hT V hV hVo _ fun _ _ _ => rfl]; rfl
  wt j k φ hφ f hf e := derivative_eq_weight_mul hC hT hV hVo hφ (finiteFunction_of_mem_polynomial hC hT hV hVo hf) e
  tw j k φ hφ f hf e hk := mem_weightHomSpan_of_derivative_eq hC hT hV hVo hφ (finiteFunction_of_mem_polynomial hC hT hV hVo hf) e hk
  hom a b n φ ψ f ha hb h := by
    have h2 := hasBilinearPart_derivative_of_weights hC hT hV hVo (a := fun _ => a) (b := fun _ => b) ha hb h
    have c1 := h.1.1
    have c2 := h2.1.1
    refine ⟨by fun_prop, fun u v => ?_⟩
    have e1 := h.2.2 u v
    have e2 := h2.2.2 u v
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at e2
    push_cast at e2 ⊢
    linear_combination e2 - (a + b : ℂ_[p]) * e1
  hom2 n a b φ ψ f ha hb h := hasBilinearPart_derivative_of_weights hC hT hV hVo ha hb h
  mul a b φ hφ ψ hψ := by
    have h1 := ew_le_homSubmodule a hφ
    have h2 := ew_le_homSubmodule b hψ
    refine ⟨_, extendByZero_mul_mem_polynomial_three hV hVo h1.1 h2.1, fun y r hr => ?_, fun v => by rw [Pi.mul_apply, xt_one_apply_coe, xt_one_apply_coe], fun v => ?_⟩
    · rw [Pi.mul_apply, Pi.mul_apply, kil_xt_one_of_mem_hm hN h1 y r hr, kil_xt_one_of_mem_hm hN h2 y r hr]
    · rw [(Top.senFunctions_innerNilpotentAlgebraStep_holds p hC.1.1 F _ T hT).2.2 _ (xt_one_mem_fn_of_isHom hC hT hV hVo h1.1) _ (xt_one_mem_fn_of_isHom hC hT hV hVo h2.1),
        senOperator_xt_one_of_mem_ew hC hT hV hVo hφ, senOperator_xt_one_of_mem_ew hC hT hV hVo hψ]
      simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, xt_one_apply_coe]
      ring
  top f hf h1 hk _ := exists_hasBilinearPart_homsKillingCusps hC hV hVo hf h1 hk

theorem galoisAction_mem_cuspNormalSubgroup {B : ClosedSurfaceGroupGalois.L0.Base p} (c : ClosedSurfaceGroupGalois.L0.Cap p B) (σ : B.H0) :
    ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup c.F), c.ρ σ r ∈ (ClosedNormalSubgroupData.N : Subgroup c.F) := fun r hr =>
  (c.pr_ker _).1 (by rw [c.pr_eq, (c.pr_ker r).2 hr, map_one])

theorem basicProperties_derivative_of_prime (p : ℕ) [Fact p.Prime] : BasicProperties₂ p := fun B c _ hT _ hV =>
  derivative_basic_properties_of_openNormal (DepthThreeHypothesesOverSubgroup.cappedGroupContext_holds p B c) hT (galoisAction_mem_cuspNormalSubgroup c) hV.1 hV.2.1 hV.2.2

end
end AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
