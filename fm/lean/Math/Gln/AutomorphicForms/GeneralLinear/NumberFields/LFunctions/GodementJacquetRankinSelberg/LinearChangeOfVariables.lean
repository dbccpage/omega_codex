import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.ProductMeasureScaling

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting
namespace MatrixNormsChangeOfVariables
variable {F : Type} [NormedField F] [IsUltrametricDist F] {n : ℕ}

theorem norm_mul (x y : Mx n F) : ‖mul x y‖ ≤ ‖x‖ * ‖y‖ := (norm_le_iff (by positivity)).2 fun i k => by
  rw [mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
  rw [_root_.norm_mul]
  gcongr <;> apply entry_le

theorem norm_det {x : Mx n F} (h : ‖x‖ ≤ 1) : ‖(of x).det‖ ≤ 1 := by
  rw [det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  have : ‖∏ i, of x (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_induction _ (fun r : ℝ => 0 ≤ r ∧ r ≤ 1) (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩) ⟨zero_le_one, le_rfl⟩
      (fun i _ => ⟨norm_nonneg _, (entry_le x _ _).trans h⟩) |>.2
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simpa [e] using this

theorem unit (k : Mx n F) (h : ‖k - one‖ < 1) : ‖(of k).det‖ = 1 ∧ ‖inv k - one‖ ≤ ‖k - one‖ := by
  have hd : (of k).det ≠ 0 := by
    intro e
    obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.2 e
    have e0 : mul k (fun i _ => v i) = 0 := funext fun i => funext fun _ => congrFun e i
    have h1 := norm_mul (k - one) fun i _ => v i
    rw [sub_mul, e0, one_mul, zero_sub, norm_neg] at h1
    have h2 : ‖(fun i _ => v i : Mx n F)‖ = 0 := by nlinarith [norm_nonneg (fun i _ => v i : Mx n F)]
    exact hv (funext fun i => congrFun (congrFun (norm_eq_zero.1 h2) i) i)
  have h1 := norm_mul (inv k) (k - one)
  rw [mul_sub, inv_mul hd, mul_one, norm_sub_rev] at h1
  have hm (x : Mx n F) : ‖x‖ ≤ max ‖x - one‖ 1 := by
    refine (norm_le_iff (by positivity)).2 fun i k => ?_
    have := IsUltrametricDist.norm_add_le_max ((x - one : Mx n F) i k) ((one : Mx n F) i k)
    rw [Pi.sub_apply, Pi.sub_apply, sub_add_cancel] at this
    exact this.trans (max_le_max (entry_le (x - one) i k) ((entry_le one i k).trans norm_one_le))
  have h2 : ‖inv k‖ ≤ 1 := by
    rcases le_max_iff.1 (hm (inv k)) with h2 | h2
    · nlinarith [norm_nonneg (inv k)]
    · exact h2
  refine ⟨le_antisymm (norm_det ((hm k).trans (max_le h.le le_rfl))) ?_, by nlinarith [norm_nonneg (k - one)]⟩
  have := norm_det h2
  rwa [det_inv, norm_inv, inv_le_one₀ (norm_pos_iff.2 hd)] at this

variable [ProperSpace F] [MeasurableSpace F] [BorelSpace F] {μ : Measure F} {ψ : AddChar F ℂ} {δ : Fˣ}

omit [IsUltrametricDist F] in
theorem scale (H : IsSelfDual μ ψ δ) (a : F) (ha : a ≠ 0) : μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ := by
  have := H.haar
  have : (μ.map (a * ·)).IsAddHaarMeasure :=
    AddEquiv.isAddHaarMeasure_map μ { Equiv.mulLeft₀ a ha with map_add' := _root_.mul_add a } (continuous_const_mul a) (continuous_const_mul a⁻¹)
  have e := Measure.isAddLeftInvariant_eq_smul (μ.map (a * ·)) μ
  generalize Measure.addHaarScalarFactor (μ.map (a * ·)) μ = c at e
  have e1 := congrArg (·.real {x | ‖x‖ ≤ ‖(1 : Fˣ).val‖}) e
  have hp := norm_pos_iff.2 ha
  have e2 : (a * ·) ⁻¹' {x | ‖x‖ ≤ ‖(1 : Fˣ).val‖} = {x | ‖x‖ ≤ ‖(Units.mk0 a ha)⁻¹.val‖} := by
    ext x; simp [← one_div, le_div_iff₀ hp, mul_comm]
  simp only [Measure.real] at e1
  rw [Measure.map_apply (measurable_const_mul a) (isClosed_le continuous_norm continuous_const).measurableSet, e2, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.toReal_mul, ← Measure.real, ← Measure.real, H.ball, H.ball, ← mul_div_assoc, div_left_inj' (Real.sqrt_pos.2 (norm_pos_iff.2 δ.ne_zero)).ne'] at e1
  have e3 : ‖a‖⁻¹ = c := by simpa using e1
  rw [e, e3, ENNReal.ofReal_coe_nnreal, ENNReal.smul_def]

omit [IsUltrametricDist F] in
theorem right_map (H : IsSelfDual μ ψ δ) (g : Mx n F) (hg : (of g).det ≠ 0) : (mat μ n).map (mul · g) = ENNReal.ofReal (‖(of g).det‖⁻¹ ^ n) • mat μ n := by
  have := H.haar
  have := H.haarVec n
  have h := vec_map μ (scale H) (of g)ᵀ (by rwa [det_transpose])
  rw [det_transpose] at h
  have h' := rows_map (ι := Fin n) (vec μ n) _ (cont_mulVec (of g)ᵀ).measurable ‖(of g).det‖⁻¹.toNNReal h
  rw [ENNReal.ofReal, Real.toNNReal_pow (by positivity), ← ENNReal.smul_def]
  have e : (mul · g) = fun (x : Mx n F) i => (of g)ᵀ *ᵥ x i := by
    ext x i k; simp [mul_apply, mulVec, dotProduct, mul_comm]
  rw [Fintype.card_fin] at h'
  rw [e]; exact h'

omit [IsUltrametricDist F] in
theorem left_map (H : IsSelfDual μ ψ δ) (g : Mx n F) (hg : (of g).det ≠ 0) : (mat μ n).map (mul g) = ENNReal.ofReal (‖(of g).det‖⁻¹ ^ n) • mat μ n := by
  have := H.haar
  have T : MeasurePreserving (fun (x : Mx n F) i k => x k i) (mat μ n) (mat μ n) := perm_mp μ (Equiv.prodComm _ _)
  have hd : (of fun i k => g k i).det = (of g).det := det_transpose (of g)
  have m : Measurable (mul · fun i k => g k i) := (continuous_mul continuous_id continuous_const).measurable
  have e : mul g = (fun (x : Mx n F) i k => x k i) ∘ (mul · fun i k => g k i) ∘ fun (x : Mx n F) i k => x k i := by
    ext x i k; simp [mul_apply, mul_comm]
  rw [e, ← Measure.map_map T.measurable (m.comp T.measurable), ← Measure.map_map m T.measurable, T.map_eq, right_map H _ (by rwa [hd]), map_smul' _ _ T.measurable, T.map_eq, hd]

theorem move (H : IsSelfDual μ ψ δ) (h : Mx n F) (t : ℝ) (hd : (of h).det ≠ 0) (ht : 0 < t) :
    ∀ᶠ t' in 𝓝[>] 0, ∀ L W, Partial μ ψ L t W → Partial μ ψ L t' (right h W) := by
  have hc : ContinuousAt (fun t' : ℝ => ‖inv h‖ * t' * ‖h‖) 0 := by fun_prop
  filter_upwards [nhdsWithin_le_nhds (hc.eventually_lt continuousAt_const (by simpa using ht))] with t' hb L W hW
  refine ⟨?_, fun u x hu hL => by simp only [right, mul_assoc, hW.left u _ hu hL], fun k hk x => ?_⟩
  · have e : (twoSided (g := one) (by simp) hd : Mx n F → Mx n F) = (mul · h) := funext fun x => congrArg (mul · h) (one_mul x)
    have := (locallyIntegrable_map_homeomorph (twoSided (g := one) (by simp) hd) (f := W) (μ := mat μ n)).1 (by
      rw [e, right_map H h hd]
      intro x
      obtain ⟨s, hs, hi⟩ := hW.int x
      refine ⟨s, hs, ?_⟩
      rw [IntegrableOn, Measure.restrict_smul]
      exact Integrable.smul_measure hi ENNReal.ofReal_ne_top)
    rwa [e] at this
  · have e : mul (mul x k) h = mul (mul x h) (mul (mul (inv h) k) h) := by
      simp only [← mul_assoc]; rw [mul_assoc x h, mul_inv hd, mul_one]
    simp only [right]
    rw [e, hW.level]
    rw [← inv_mul hd, ← sub_mul]
    nth_rewrite 2 [← mul_one (inv h)]
    rw [← mul_sub]
    refine (norm_mul _ _).trans (le_trans ?_ hb.le)
    gcongr
    exact (norm_mul _ _).trans (by gcongr)
end MatrixNormsChangeOfVariables
open MatrixNormsChangeOfVariables

theorem s_basic : St_basic := by
  intro F _ _ _ _ _ μ ψ δ n H _
  have := H.haar
  refine ⟨⟨H.haar, H.small, fun x => H.norm (-x), fun y => ?_, H.ball⟩, fun g hg => ⟨vec_map μ (scale H) _ hg, left_map H g hg, right_map H g hg⟩,
    perm_mp μ, MatrixNormsChangeOfVariables.norm_mul, unit, move H⟩
  simpa [AddChar.inv_apply] using H.ker (-y)

end WeightedShifting
