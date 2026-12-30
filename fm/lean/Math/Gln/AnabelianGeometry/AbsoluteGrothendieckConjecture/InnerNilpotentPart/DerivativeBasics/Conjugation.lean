import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.Basic

namespace AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

theorem cj_mem_hm (hV : V.Normal) (q : F) {φ : V → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p V) : cj p hV q φ ∈ HomsKillingCusps p V := by
  refine ⟨⟨hφ.1.1.comp (Continuous.subtype_mk (by fun_prop) _), fun u v => ?_⟩, fun r hr => hφ.2 _ ?_⟩
  · simp only [cj]
    rw [← hφ.1.2]
    exact congrArg φ (Subtype.ext (by simp [mul_assoc]))
  · simpa using ClosedNormalSubgroupData.nrm.conj_mem (r : F) hr q⁻¹

theorem comp_conj_mem_pol (hV : V.Normal) (q : F) {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ Pol p V j) :
    (fun y => f (q⁻¹ * y * q)) ∈ Pol p V j := mul_left_mem_polynomial hV (comp_mul_right_mem_pol hf q) q⁻¹

omit [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] in
theorem ac_conj (σ : padicInertiaSubgroup p) (y z : F) :
    (ac p ρ σ z)⁻¹ * ac p ρ σ y * ac p ρ σ z = ac p ρ σ (z⁻¹ * y * z) := by
  rw [inertiaAction_map_mul, inertiaAction_map_mul, inertiaAction_map_inv]

def translateDerivativeAt (T : Module.End ℂ_[p] (F → ℂ_[p])) (V : Subgroup F) (q : F) : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
  (LinearMap.proj q).comp (T.comp ((LinearMap.funLeft ℂ_[p] ℂ_[p] fun y : F => q⁻¹ * y).comp (extendByZeroLinear p V)))

variable (hC : FirstOrderJetsCompleteCurves.Ctx p ρ) (hT : IsSen p (ac p ρ) T) (hV : V.Normal) (hVo : IsOpen (V : Set F))
include hC hT hV hVo

theorem senOperator_comp_conj_eq_add_sum (q : F) {n : ℕ} {φ κ : Fin n → V → ℂ_[p]} {f : F → ℂ_[p]} (hφ : ∀ i, φ i ∈ HomsKillingCusps p V)
    (hκ : ∀ i, κ i ∈ HomsKillingCusps p V) (h : HasBilinearPart p V φ κ f) (v : V) :
    T (fun y => f (q⁻¹ * y * q)) v = T f (q⁻¹ * v * q) +
      ∑ i, (translateDerivativeAt T V q (φ i) * cj p hV q (κ i) v - translateDerivativeAt T V q (κ i) * cj p hV q (φ i) v) := by
  obtain ⟨K, hKo, hK⟩ := exists_open_subgroup_stabilizing_cosets hC hVo
  have tF : ∀ ψ ∈ HomsKillingCusps p V, (fun y => xt p V 1 ψ (q⁻¹ * y)) ∈ Fn p (ac p ρ) := fun ψ hψ =>
    finiteFunction_of_mem_polynomial hC hT hV hVo (mul_left_mem_polynomial hV (WeightFrameBasis.extendByZero_hom_mem_Pol_two p hVo ψ hψ.1) q⁻¹)
  have cF : ∀ ψ ∈ HomsKillingCusps p V, xt p V 1 (cj p hV q ψ) ∈ Fn p (ac p ρ) := fun ψ hψ =>
    xt_one_mem_fn_of_isHom hC hT hV hVo (cj_mem_hm hV q hψ).1
  have nF : ∀ ψ ∈ HomsKillingCusps p V, -ψ ∈ HomsKillingCusps p V := fun ψ hψ => (homsKillingCuspsSubmodule p V).neg_mem hψ
  have key := derivative_leibniz_on_stable_sets hC.1.1 hT (fun y z => z⁻¹ * y * z) ac_conj hKo (hK 1) (hK q) (ι := Fin n ⊕ Fin n)
    (a := Sum.elim (fun i => xt p V 1 (cj p hV q (φ i))) fun i => xt p V 1 (cj p hV q (κ i)))
    (g := Sum.elim (fun i y => xt p V 1 (κ i) (q⁻¹ * y)) fun i y => xt p V 1 (-φ i) (q⁻¹ * y))
    (by rintro (i | i); exacts [cF _ (hφ i), cF _ (hκ i)])
    (by rintro (i | i); exacts [tF _ (hκ i), tF _ (nF _ (hφ i))])
    (finiteFunction_of_mem_polynomial hC hT hV hVo h.1) (finiteFunction_of_mem_polynomial hC hT hV hVo (comp_conj_mem_pol hV q h.1))
    (finiteFunction_of_mem_polynomial hC hT hV hVo ((polynomialFunctionSubmodule p V 0).zero_mem)) (fun y hy z hz => by
      let w : V := ⟨y, by simpa using hy⟩
      let w' : V := ⟨q⁻¹ * w * q, by simpa using hV.conj_mem w w.2 q⁻¹⟩
      let u : V := ⟨q⁻¹ * z, hV.mem_comm hz⟩
      have e0 : z⁻¹ * y * z = (u⁻¹ * w' : V) * u := by simp [u, w', w, mul_assoc]
      have e1 := h.2.2 (u⁻¹ * w') u
      have e2 := h.2.2 u (u⁻¹ * w')
      have e3 : ∀ ψ ∈ HomsKillingCusps p V, ψ (u⁻¹ * w') = ψ w' - ψ u := fun ψ hψ => by
        have := hψ.1.2 u (u⁻¹ * w')
        rw [mul_inv_cancel_left] at this
        linear_combination -this
      rw [← Subgroup.coe_mul, mul_inv_cancel_left] at e2
      have e4 : ∀ ψ : V → ℂ_[p], xt p V 1 (cj p hV q ψ) y = ψ w' := fun ψ => xt_one_apply_coe (cj p hV q ψ) w
      have e5 : ∀ ψ : V → ℂ_[p], xt p V 1 ψ (q⁻¹ * z) = ψ u := fun ψ => xt_one_apply_coe ψ u
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, e4, e5, Pi.zero_apply, Pi.neg_apply, e0,
        ← Finset.sum_add_distrib]
      have e6 : ∑ i, (φ i w' * κ i u + κ i w' * -φ i u) =
          ∑ i, φ i (u⁻¹ * w') * κ i u - ∑ i, φ i u * κ i (u⁻¹ * w') := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [e3 _ (hφ i), e3 _ (hκ i)]; ring
      rw [e6, ← e1, ← e2]
      show _ - f w' - 0 = _
      ring) v (by simp) q (by simp)
  have z : ∀ ψ ∈ HomsKillingCusps p V, xt p V 1 ψ (q⁻¹ * q) = 0 := fun ψ hψ => by
    rw [inv_mul_cancel]
    exact (xt_one_apply_coe ψ 1).trans (hψ.2 1 (one_mem _))
  have t : ∀ ψ : V → ℂ_[p], T (fun y => xt p V 1 ψ (q⁻¹ * y)) q = translateDerivativeAt T V q ψ := fun _ => rfl
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, t, xt_one_apply_coe, map_zero, map_neg, Pi.zero_apply,
    fun i => z _ (hκ i), fun i => z _ (nF _ (hφ i)), mul_zero, zero_add, ← Finset.sum_add_distrib] at key
  rw [show ∑ i, (translateDerivativeAt T V q (φ i) * cj p hV q (κ i) v - translateDerivativeAt T V q (κ i) * cj p hV q (φ i) v) =
    -∑ i, (cj p hV q (φ i) v * translateDerivativeAt T V q (κ i) + cj p hV q (κ i) v * -translateDerivativeAt T V q (φ i)) by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring, ← key]
  ring

theorem cj_mem_ew (q : F) {k : ℤ} {φ : V → ℂ_[p]} (hφ : φ ∈ WeightHomSpan p ρ V k) : cj p hV q φ ∈ WeightHomSpan p ρ V k := by
  have h1 := ew_le_homSubmodule k hφ
  have hP := WeightFrameBasis.extendByZero_hom_mem_Pol_two p hVo φ h1.1
  have e : ∀ v : V, xt p V 1 φ (q⁻¹ * v * q) = cj p hV q φ v := fun v =>
    xt_one_apply_coe φ ⟨q⁻¹ * v * q, by simpa using hV.conj_mem v v.2 q⁻¹⟩
  refine mem_weightHomSpan_of_derivative_eq hC hT hV hVo (cj_mem_hm hV q h1) (finiteFunction_of_mem_polynomial hC hT hV hVo (comp_conj_mem_pol hV q hP)) e fun v => ?_
  rw [senOperator_comp_conj_eq_add_sum hC hT hV hVo q (n := 0) (φ := ![]) (κ := ![]) (fun i => i.elim0) (fun i => i.elim0)
    ⟨polynomial_subset_polynomial_succ hV 2 hP, (xt_one_apply_coe φ 1).trans (h1.2 1 (one_mem _)), fun u w => by
      rw [← Subgroup.coe_mul, xt_one_apply_coe, xt_one_apply_coe, xt_one_apply_coe, h1.1.2]; simp⟩ v, senOperator_xt_one_of_mem_ew hC hT hV hVo hφ]
  simp [e]

end
end AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
