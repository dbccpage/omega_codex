import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.CharacterInterpolation

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting
namespace TestFunctionsFourierInversion
variable {F : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F] {μ : Measure F} {ψ : AddChar F ℂ} {δ : Fˣ} {n : ℕ}

theorem ball' (H : IsSelfDual μ ψ δ) (a : Fˣ) (b y : F) :
    ∫ x, (if ‖x - b‖ ≤ ‖a.val‖ then ψ (x * y) else 0) ∂μ = if ‖a.val * y‖ ≤ ‖δ.val‖ then (‖a.val‖ / √‖δ.val‖ : ℝ) * ψ (b * y) else 0 := by
  have := H.haar
  split_ifs with h
  · have e (x : F) : (if ‖x + b - b‖ ≤ ‖a.val‖ then ψ ((x + b) * y) else 0) = {x : F | ‖x‖ ≤ ‖a.val‖}.indicator (fun _ => ψ (b * y)) x := by
      rw [add_sub_cancel_right, Set.indicator_apply]
      refine if_ctx_congr Iff.rfl (fun hx => H.congr ?_) fun _ => rfl
      rw [← _root_.sub_mul, add_sub_cancel_right]
      refine le_trans ?_ h
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg y)
    rw [← integral_add_right_eq_self _ b]
    simp only [e]
    rw [integral_indicator_const _ (isClosed_le continuous_norm continuous_const).measurableSet, H.ball, Complex.real_smul]
  · rw [← H.ker] at h
    obtain ⟨z, hz⟩ := not_forall.1 h
    obtain ⟨hz, h1⟩ := Classical.not_imp.1 hz
    have hs (x : F) : ‖x + z * a - x‖ ≤ ‖a.val‖ := by
      rw [add_sub_cancel_left, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hz
    have e (x : F) : (if ‖x + z * a - b‖ ≤ ‖a.val‖ then ψ ((x + z * a) * y) else 0) = ψ (z * (a * y)) * if ‖x - b‖ ≤ ‖a.val‖ then ψ (x * y) else 0 := by
      rw [mul_ite, mul_zero, ← AddChar.map_add_eq_mul]
      exact if_congr ⟨tri (by rw [norm_sub_rev]; exact hs x), tri (hs x)⟩ (congrArg ψ (by ring)) rfl
    have := integral_add_right_eq_self (μ := μ) (fun x => if ‖x - b‖ ≤ ‖a.val‖ then ψ (x * y) else 0) (z * a)
    simp only [e] at this
    rw [integral_const_mul, ← sub_eq_zero, ← sub_one_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)

theorem map_sum {A ι : Type} [AddCommMonoid A] (χ : AddChar A ℂ) (s : Finset ι) (f : ι → A) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

theorem prod_ite {p : Fin n → Fin n → Prop} [∀ i k, Decidable (p i k)] {q : Prop} [Decidable q] (h : q ↔ ∀ i k, p i k) (f : Fin n → Fin n → ℂ) :
    (∏ i, ∏ k, if p i k then f i k else 0) = if q then ∏ i, ∏ k, f i k else 0 := by
  split_ifs with hq
  · simp [h.1 hq]
  · obtain ⟨i, hi⟩ := not_forall.1 (mt h.2 hq)
    obtain ⟨k, hk⟩ := not_forall.1 hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]))

def ballTruncatedMatrixCharacter (ψ : AddChar F ℂ) (a : Fˣ) (b c x : Mx n F) : ℂ := if ‖x - b‖ ≤ ‖a.val‖ then ψ (of x * of c).trace else 0

theorem integral_ballTruncatedMatrixCharacter (H : IsSelfDual μ ψ δ) (a : Fˣ) (b c : Mx n F) :
    ∫ x, ballTruncatedMatrixCharacter ψ a b c x ∂mat μ n = (((‖a.val‖ / √‖δ.val‖ : ℝ) : ℂ) ^ n) ^ n * ballTruncatedMatrixCharacter ψ (δ / a) 0 b c := by
  have := H.haar
  have := H.haarVec n
  have tr (x y : Mx n F) : ψ (of x * of y).trace = ∏ i, ∏ k, ψ (x i k * y k i) := by
    simp only [← map_sum]; rfl
  have e (x : Mx n F) : ballTruncatedMatrixCharacter ψ a b c x = ∏ i, ∏ k, if ‖x i k - b i k‖ ≤ ‖a.val‖ then ψ (x i k * c k i) else 0 := by
    rw [ballTruncatedMatrixCharacter, tr]
    exact (prod_ite (norm_le_iff (norm_nonneg _)) _).symm
  have e1 (i : Fin n) : ∫ r, ∏ k, (if ‖r k - b i k‖ ≤ ‖a.val‖ then ψ (r k * c k i) else 0) ∂vec μ n = _ :=
    integral_fintype_prod_eq_prod (fun k (z : F) => if ‖z - b i k‖ ≤ ‖a.val‖ then ψ (z * c k i) else 0)
  simp only [e]
  rw [mat, integral_fintype_prod_eq_prod fun i (r : Fin n → F) => ∏ k, if ‖r k - b i k‖ ≤ ‖a.val‖ then ψ (r k * c k i) else 0]
  simp only [e1, ball' H]
  rw [ballTruncatedMatrixCharacter, trace_mul_comm, tr, mul_ite, mul_zero]
  refine (prod_ite ?_ _).trans (if_congr Iff.rfl (by simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]) rfl)
  rw [sub_zero, norm_le_iff (norm_nonneg _), forall_comm]
  simp only [Units.val_div_eq_div_val, norm_div, norm_mul, le_div_iff₀' (norm_pos_iff.2 a.ne_zero)]

theorem transform_truncatedCharacter (H : IsSelfDual μ ψ δ) (a : Fˣ) (b c y : Mx n F) :
    transform μ ψ (ballTruncatedMatrixCharacter ψ a b c) y = (((‖a.val‖ / √‖δ.val‖ : ℝ) : ℂ) ^ n) ^ n * ballTruncatedMatrixCharacter ψ (δ / a) 0 b (c + y) := by
  rw [← integral_ballTruncatedMatrixCharacter H, transform]
  congr 1
  ext x
  simp only [ballTruncatedMatrixCharacter, ite_mul, zero_mul, ← AddChar.map_add_eq_mul, ← trace_add, ← Matrix.mul_add, of_add_of]

omit [IsUltrametricDist F] [ProperSpace F] [BorelSpace F] in
theorem char_const (H : IsSelfDual μ ψ δ) (c : Mx n F) : IsLocallyConstant fun x : Mx n F => ψ (of x * of c).trace :=
  H.locallyConstant.comp_continuous (Continuous.matrix_trace (A := fun x => of (mul x c)) (continuous_mul continuous_id continuous_const))

omit [BorelSpace F] in
theorem isTest_wave₂ (H : IsSelfDual μ ψ δ) (a : Fˣ) (b c : Mx n F) : IsTest (ballTruncatedMatrixCharacter ψ a b c) := by
  refine IsTest.of_bounded (R := ‖a.val‖ + ‖b‖) ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_) fun x hx => ?_
  · filter_upwards [Metric.closedBall_mem_nhds x (norm_pos_iff.2 a.ne_zero), (char_const H c).eventually_eq x] with y hy e
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    exact if_congr ⟨triMat (by rwa [norm_sub_rev]), triMat hy⟩ e rfl
  · have : ‖x - b‖ ≤ ‖a.val‖ := by_contra fun h => hx (if_neg h)
    linarith [norm_sub_norm_le x b]

omit [IsUltrametricDist F] in
theorem transform_add (H : IsSelfDual μ ψ δ) {Φ Ψ : Mx n F → ℂ} (h : IsTest Φ) (h' : IsTest Ψ) : transform μ ψ (Φ + Ψ) = transform μ ψ Φ + transform μ ψ Ψ := by
  have := H.haarMat n
  ext y
  have l : LocallyIntegrable _ (mat μ n) := (char_const H y).continuous.locallyIntegrable
  simp only [transform, Pi.add_apply, _root_.add_mul]
  exact integral_add (h.integrable_mul l) (h'.integrable_mul l)

omit [IsUltrametricDist F] [ProperSpace F] [BorelSpace F] in
theorem transform_smul (a : ℂ) (Φ : Mx n F → ℂ) : transform μ ψ (a • Φ) = a • transform μ ψ Φ := by
  ext y
  simp only [transform, Pi.smul_apply, smul_eq_mul, _root_.mul_assoc, integral_const_mul]

def good (H : IsSelfDual μ ψ δ) (n : ℕ) : Submodule ℂ (Mx n F → ℂ) where
  carrier := {Φ | IsTest Φ ∧ IsTest (transform μ ψ Φ) ∧ ∀ x, transform μ ψ (transform μ ψ Φ) x = Φ (-x)}
  zero_mem' := by
    have e : transform μ ψ (0 : Mx n F → ℂ) = 0 := funext fun y => by simp [transform]
    exact ⟨(matrixTestFunctions n F).zero_mem, by rw [e]; exact (matrixTestFunctions n F).zero_mem, fun x => by rw [e, e]; rfl⟩
  add_mem' h h' := ⟨(matrixTestFunctions n F).add_mem h.1 h'.1, by rw [transform_add H h.1 h'.1]; exact (matrixTestFunctions n F).add_mem h.2.1 h'.2.1,
    fun x => by rw [transform_add H h.1 h'.1, transform_add H h.2.1 h'.2.1, Pi.add_apply, h.2.2, h'.2.2]; rfl⟩
  smul_mem' a _ h := ⟨(matrixTestFunctions n F).smul_mem a h.1, by rw [transform_smul]; exact (matrixTestFunctions n F).smul_mem a h.2.1,
    fun x => by rw [transform_smul, transform_smul, Pi.smul_apply, h.2.2]; rfl⟩

theorem wave_mem_good (H : IsSelfDual μ ψ δ) (a : Fˣ) (b : Mx n F) : ballTruncatedMatrixCharacter ψ a b 0 ∈ good H n := by
  have e : transform μ ψ (ballTruncatedMatrixCharacter ψ a b 0) = (((‖a.val‖ / √‖δ.val‖ : ℝ) : ℂ) ^ n) ^ n • ballTruncatedMatrixCharacter ψ (δ / a) 0 b := funext fun y => by
    rw [transform_truncatedCharacter H, zero_add]; rfl
  refine ⟨isTest_wave₂ H .., by rw [e]; exact (matrixTestFunctions n F).smul_mem _ (isTest_wave₂ H ..), fun x => ?_⟩
  have v : ‖a.val‖ / √‖δ.val‖ * (‖(δ / a).val‖ / √‖δ.val‖) = 1 := by
    have ha := norm_pos_iff.2 a.ne_zero
    have hδ := norm_pos_iff.2 δ.ne_zero
    rw [Units.val_div_eq_div_val, norm_div, div_mul_div_comm, Real.mul_self_sqrt hδ.le]
    field_simp
  rw [e, transform_smul, Pi.smul_apply, transform_truncatedCharacter H, smul_eq_mul, ← _root_.mul_assoc, ← mul_pow, ← mul_pow, ← Complex.ofReal_mul, v, div_div_cancel,
    Complex.ofReal_one, one_pow, one_pow, _root_.one_mul, ballTruncatedMatrixCharacter, ballTruncatedMatrixCharacter, ← norm_neg (-x - b)]
  simp
end TestFunctionsFourierInversion
open TestFunctionsFourierInversion

theorem testFunctions_of_basic (h1 : St_basic) : TestFunctionProperties := by
  intro F _ _ _ _ _ μ ψ δ n H hn
  have U := uniform (h1 F μ ψ δ n H hn).norm
  refine ⟨U, cover, fun a b y => ?_, fun Φ h => (cover Φ 0 (good H n) h fun y _ => ?_).2, expand H⟩
  · rw [← ball' H, ← integral_indicator (isClosed_le (by fun_prop) continuous_const).measurableSet]
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  · obtain ⟨t, ht, h0⟩ := ((U Φ h).and self_mem_nhdsWithin).exists
    obtain ⟨a, ha⟩ := H.exists_small h0
    refine ⟨‖a.val‖, norm_pos_iff.2 a.ne_zero, ?_⟩
    convert (good H n).smul_mem (Φ y) (wave_mem_good H a y) using 1
    ext x
    rw [Pi.smul_apply, smul_eq_mul, ballTruncatedMatrixCharacter, mul_ite, mul_zero, near]
    refine if_ctx_congr (by simp [pi_norm_le_iff_of_nonneg (norm_nonneg a.val)]) (fun hx => ?_) fun _ => rfl
    simp [ht.1 x y (hx.trans ha.le)]

end WeightedShifting
