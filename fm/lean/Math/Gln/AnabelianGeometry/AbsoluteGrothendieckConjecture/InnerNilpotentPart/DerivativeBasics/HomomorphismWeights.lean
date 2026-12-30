import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.LocalityProductRule

namespace AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

def homsKillingCuspsSubmodule (p : ℕ) [Fact p.Prime] (V : Subgroup F) : Submodule ℂ_[p] (V → ℂ_[p]) where
  carrier := HomsKillingCusps p V
  zero_mem' := ⟨⟨continuous_const, fun _ _ => (add_zero _).symm⟩, fun _ _ => rfl⟩
  add_mem' {f g} hf hg := ⟨⟨hf.1.1.add hg.1.1, fun u v => by
    simp only [Pi.add_apply, hf.1.2 u v, hg.1.2 u v]; ring⟩, fun r hr => by
    rw [Pi.add_apply, hf.2 r hr, hg.2 r hr, add_zero]⟩
  smul_mem' c f hf := ⟨⟨hf.1.1.const_smul c, fun u v => by
    simp only [Pi.smul_apply, hf.1.2 u v, smul_add]⟩, fun r hr => by rw [Pi.smul_apply, hf.2 r hr, smul_zero]⟩

theorem ew_le_homSubmodule (k : ℤ) : WeightHomSpan p ρ V k ≤ homsKillingCuspsSubmodule p V := Submodule.span_le.2 fun φ hφ => by
  obtain ⟨⟨H, -, -, h⟩, h0⟩ := hφ
  exact ⟨h.1, h0⟩

theorem finiteDimensional_homsKillingCuspsSubmodule (hC : FirstOrderJetsCompleteCurves.Ctx p ρ) (hV : V.Normal) (hVo : IsOpen (V : Set F)) :
    FiniteDimensional ℂ_[p] (homsKillingCuspsSubmodule p V) := by
  obtain ⟨H, R, x, w, -, -, -, -, ⟨-, hsp⟩, -⟩ := U.frameExists_holds p H0 F ρ hC V hV hVo
  have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range x)
  exact Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ_[p] (Set.range x)) fun φ hφ => hsp φ hφ.1 hφ.2

theorem exists_weight_decomp_of_mem_homsKillingCusps (hC : FirstOrderJetsCompleteCurves.Ctx p ρ) (hV : V.Normal) (hVo : IsOpen (V : Set F)) {φ : V → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p V) :
    ∃ φ0 ∈ WeightHomSpan p ρ V 0, ∃ φ1 ∈ WeightHomSpan p ρ V 1, φ = φ0 + φ1 := by
  obtain ⟨H, R, x, w, hHo, hH0, -, hx, ⟨hx0, hsp⟩, -⟩ := U.frameExists_holds p H0 F ρ hC V hV hVo
  have : Submodule.span ℂ_[p] (Set.range x) ≤ WeightHomSpan p ρ V 0 ⊔ WeightHomSpan p ρ V 1 := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    have h1 : x i ∈ WeightHomSpan p ρ V (w i) := Submodule.subset_span ⟨⟨H, hHo, hH0, (hx i).2⟩, hx0 i⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hx i).1 with h | h
    · rw [h] at h1; exact Submodule.mem_sup_left h1
    · rw [h] at h1; exact Submodule.mem_sup_right h1)
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (this (hsp φ hφ.1 hφ.2))
  exact ⟨a, ha, b, hb, e.symm⟩

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] [TopologicalSpace F] in
theorem xt_one_apply_coe (φ : V → ℂ_[p]) (v : V) : xt p V 1 φ v = φ v := by
  unfold xt
  rw [dif_pos (by simp)]
  exact congrArg φ (Subtype.ext (by simp))

def extendByZeroLinear (p : ℕ) [Fact p.Prime] (V : Subgroup F) : (V → ℂ_[p]) →ₗ[ℂ_[p]] (F → ℂ_[p]) where
  toFun := xt p V 1
  map_add' f g := by funext y; simp only [xt, Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by funext y; simp only [xt, Pi.smul_apply]; split_ifs <;> simp

theorem kil_xt_one_of_mem_hm (hN : (ClosedNormalSubgroupData.N : Subgroup F) ≤ V) {φ : V → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p V) : FactorsThroughCuspQuotient (xt p V 1 φ) := by
  intro y r hr
  by_cases hy : y ∈ V
  · have := hφ.1.2 ⟨y, hy⟩ ⟨r, hN hr⟩
    rw [hφ.2 ⟨r, hN hr⟩ hr, add_zero, ← xt_one_apply_coe φ, ← xt_one_apply_coe φ] at this
    exact this
  · rw [WeightFrameBasis.extendByZero_one_apply, WeightFrameBasis.extendByZero_one_apply, dif_neg hy,
      dif_neg fun h => hy ((V.mul_mem_cancel_right (hN hr)).1 h)]

theorem exists_open_subgroup_stabilizing_cosets (hC : FirstOrderJetsCompleteCurves.Ctx p ρ) (hVo : IsOpen (V : Set F)) : ∃ K : Subgroup (padicInertiaSubgroup p),
    IsOpen (K : Set (padicInertiaSubgroup p)) ∧ ∀ q : F, ∀ σ ∈ K, ∀ y ∈ {y : F | y * q⁻¹ ∈ V}, ac p ρ σ y ∈ {y : F | y * q⁻¹ ∈ V} := by
  obtain ⟨K, hKo, -, hK⟩ := OrderOneCase.tgt_grp p ρ hC.1.2.2.2.2.1 hC.1.2.1 V hVo
  refine ⟨K, hKo, fun q σ hσ y hy => ?_⟩
  simpa [mul_assoc] using V.mul_mem (hK σ hσ y) hy

theorem exists_open_subgroup_stabilizing (hC : FirstOrderJetsCompleteCurves.Ctx p ρ) (hVo : IsOpen (V : Set F)) : ∃ K : Subgroup (padicInertiaSubgroup p),
    IsOpen (K : Set (padicInertiaSubgroup p)) ∧ ∀ σ ∈ K, ∀ y ∈ (V : Set F), ac p ρ σ y ∈ (V : Set F) := by
  obtain ⟨K, hKo, hK⟩ := exists_open_subgroup_stabilizing_cosets hC hVo
  exact ⟨K, hKo, by simpa using hK 1⟩

variable (hC : FirstOrderJetsCompleteCurves.Ctx p ρ) (hT : IsSen p (ac p ρ) T) (hV : V.Normal) (hVo : IsOpen (V : Set F))
include hC hT hV hVo

theorem finiteFunction_of_mem_polynomial {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ Pol p V j) : f ∈ Fn p (ac p ρ) :=
  ((U.poly_difference_finite_dim p H0 F ρ hC T hT V hV hVo j).1 f hf).1

theorem xt_one_mem_fn_of_isHom {φ : V → ℂ_[p]} (hφ : isContinuousHomToCp p V φ) : xt p V 1 φ ∈ Fn p (ac p ρ) :=
  finiteFunction_of_mem_polynomial hC hT hV hVo (WeightFrameBasis.extendByZero_hom_mem_Pol_two p hVo φ hφ)

theorem senOperator_xt_one_of_mem_ew {k : ℤ} {φ : V → ℂ_[p]} (hφ : φ ∈ WeightHomSpan p ρ V k) : T (xt p V 1 φ) = (k : ℂ_[p]) • xt p V 1 φ := by
  show T (extendByZeroLinear p V φ) = _ • extendByZeroLinear p V φ
  induction hφ using Submodule.span_induction with
  | mem φ h =>
    obtain ⟨⟨H, hHo, -, hE⟩, -⟩ := h
    obtain ⟨K, hKo, hK0, hK⟩ := OrderOneCase.tgt_grp p ρ hC.1.2.2.2.2.1 hC.1.2.1 V hVo
    exact Top.weightVectorIsEigenvector_holds p hC.1.1 F _ T hT _ (xt_one_mem_fn_of_isHom hC hT hV hVo hE.1) (K ⊓ H) k (FiniteFunctionAlgebra.alg_open_inf p hKo hHo)
      (WeightFrameBasis.extendByZero_weight p ρ hK0 (OrderOneCase.tgt_keeps p ρ V K hK) k φ hE)
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb, smul_add]
  | smul c a _ ha => rw [map_smul, map_smul, ha, smul_comm]

theorem derivative_eq_derivative_extendByZero {f : F → ℂ_[p]} (hf : f ∈ Fn p (ac p ρ)) {φ : V → ℂ_[p]} (hφ : isContinuousHomToCp p V φ)
    (e : ∀ v : V, f v = φ v) (v : V) : T f v = T (xt p V 1 φ) v := by
  obtain ⟨K, hKo, hK⟩ := exists_open_subgroup_stabilizing hC hVo
  exact derivative_congr_on_stable_set hC.1.1 hT hf (xt_one_mem_fn_of_isHom hC hT hV hVo hφ) hKo hK (fun y hy => (e ⟨y, hy⟩).trans (xt_one_apply_coe φ ⟨y, hy⟩).symm) v v.2

theorem derivative_eq_weight_mul {k : ℤ} {φ : V → ℂ_[p]} (hφ : φ ∈ WeightHomSpan p ρ V k) {f : F → ℂ_[p]} (hf : f ∈ Fn p (ac p ρ))
    (e : ∀ v : V, f v = φ v) (v : V) : T f v = k * φ v := by
  rw [derivative_eq_derivative_extendByZero hC hT hV hVo hf (ew_le_homSubmodule k hφ).1 e, senOperator_xt_one_of_mem_ew hC hT hV hVo hφ, Pi.smul_apply, xt_one_apply_coe, smul_eq_mul]

theorem derivative_eq_weightOne_part {φ0 φ1 : V → ℂ_[p]} (h0 : φ0 ∈ WeightHomSpan p ρ V 0) (h1 : φ1 ∈ WeightHomSpan p ρ V 1) {f : F → ℂ_[p]}
    (hf : f ∈ Fn p (ac p ρ)) (e : ∀ v : V, f v = φ0 v + φ1 v) (v : V) : T f v = φ1 v := by
  rw [derivative_eq_derivative_extendByZero hC hT hV hVo hf ((homsKillingCuspsSubmodule p V).add_mem (ew_le_homSubmodule 0 h0) (ew_le_homSubmodule 1 h1)).1 e]
  show T (extendByZeroLinear p V (φ0 + φ1)) v = _
  rw [map_add, map_add]
  show T (xt p V 1 φ0) v + T (xt p V 1 φ1) v = _
  rw [senOperator_xt_one_of_mem_ew hC hT hV hVo h0, senOperator_xt_one_of_mem_ew hC hT hV hVo h1]
  simp [xt_one_apply_coe]

theorem mem_weightHomSpan_of_derivative_eq {k : ℤ} {φ : V → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p V) {f : F → ℂ_[p]} (hf : f ∈ Fn p (ac p ρ))
    (e : ∀ v : V, f v = φ v) (hk : ∀ v : V, T f v = k * φ v) : φ ∈ WeightHomSpan p ρ V k := by
  obtain ⟨φ0, h0, φ1, h1, rfl⟩ := exists_weight_decomp_of_mem_homsKillingCusps hC hV hVo hφ
  have e1 : ∀ v, φ1 v = k * (φ0 v + φ1 v) := fun v => (derivative_eq_weightOne_part hC hT hV hVo h0 h1 hf e v).symm.trans (hk v)
  by_cases k0 : k = 0
  · subst k0
    rwa [show φ1 = 0 from funext fun v => by simpa using e1 v, add_zero]
  have kc : (k : ℂ_[p]) ≠ 0 := by exact_mod_cast k0
  have h01 : φ0 ∈ WeightHomSpan p ρ V 1 := by
    convert (WeightHomSpan p ρ V 1).smul_mem ((1 - k) / k) h1 using 1
    funext v
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -e1 v
  have z : φ0 = 0 := funext fun v => by
    have a := derivative_eq_weight_mul hC hT hV hVo h0 (xt_one_mem_fn_of_isHom hC hT hV hVo (ew_le_homSubmodule 0 h0).1) (xt_one_apply_coe φ0) v
    have b := derivative_eq_weight_mul hC hT hV hVo h01 (xt_one_mem_fn_of_isHom hC hT hV hVo (ew_le_homSubmodule 0 h0).1) (xt_one_apply_coe φ0) v
    rw [a] at b
    simpa using b.symm
  subst z
  rw [zero_add]
  by_cases k1 : k = 1
  · rwa [k1]
  have kc1 : (1 : ℂ_[p]) - k ≠ 0 := sub_ne_zero.2 (by exact_mod_cast Ne.symm k1)
  rw [show φ1 = 0 from funext fun v => (mul_eq_zero.1 (show (1 - (k : ℂ_[p])) * φ1 v = 0 by
    have := e1 v
    rw [Pi.zero_apply] at this
    linear_combination this)).resolve_left kc1]
  exact zero_mem _

end
end AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
