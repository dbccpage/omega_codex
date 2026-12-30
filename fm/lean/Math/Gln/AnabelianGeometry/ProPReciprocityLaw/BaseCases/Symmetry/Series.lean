import Mathlib

set_option autoImplicit false

open scoped Topology
open Filter PowerSeries

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Symmetry

section Ultrametric

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {x y : K} {r : ℝ}

theorem norm_add_le_bound (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_sub_le_bound (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r :=
  sub_eq_add_neg x y ▸ norm_add_le_bound hx (by rwa [norm_neg])

omit [IsUltrametricDist K] in
theorem norm_mul_le_bound (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ r) : ‖x * y‖ ≤ r := by
  simpa only [one_mul] using norm_mul_le_of_le hx hy

theorem norm_eq_of_norm_sub_lt (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne

theorem norm_le_of_hasSum {a : ℕ → K} (h : HasSum a x) (ha : ∀ n, ‖a n‖ ≤ r) : ‖x‖ ≤ r :=
  h.tsum_eq ▸ IsUltrametricDist.norm_tsum_le_of_forall_le ha

theorem norm_pow_remainder_le (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (n : ℕ) :
    ‖x ^ (n + 2) - y ^ (n + 2) - (n + 2) * y ^ (n + 1) * (x - y)‖ ≤ r ^ n * ‖x - y‖ ^ 2 := by
  induction n with
  | zero => rw [pow_zero, one_mul, ← norm_pow]; apply le_of_eq; congr 1; push_cast; ring
  | succ n ih =>
    have h1 := norm_mul_le_of_le hx ih
    rw [← mul_assoc, ← pow_succ'] at h1
    have h2 : ‖y ^ (n + 1) * (x - y) ^ 2‖ ≤ r ^ (n + 1) * ‖x - y‖ ^ 2 := by
      rw [norm_mul, norm_pow, norm_pow]; gcongr
    refine le_of_eq_of_le ?_ (norm_add_le_bound h1
      (norm_mul_le_bound (IsUltrametricDist.norm_natCast_le_one K (n + 2)) h2))
    congr 1; push_cast; ring

end Ultrametric

variable {q : ℕ} [Fact q.Prime]

theorem radius_pos : 0 < (q : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out))

theorem radius_lt_one : (q : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out))

theorem norm_zero_le_radius : ‖(0 : ℂ_[q])‖ ≤ (q : ℝ)⁻¹ := by simp

theorem norm_natCast_eq (n : ℕ) : ‖(n : ℂ_[q])‖ = ‖(n : ℚ_[q])‖ := by
  rw [← map_natCast (algebraMap ℚ_[q] ℂ_[q]), norm_algebraMap']

theorem norm_prime : ‖(q : ℂ_[q])‖ = (q : ℝ)⁻¹ := by rw [norm_natCast_eq, Padic.norm_p]

theorem eventually_mem_disc {w : ℂ_[q]} (hw : ‖w‖ ≤ (q : ℝ)⁻¹) : ∀ᶠ x in 𝓝 w, ‖x‖ ≤ (q : ℝ)⁻¹ := by
  filter_upwards [Metric.closedBall_mem_nhds w (radius_pos (q := q))] with x hx
  simpa using norm_add_le_bound (mem_closedBall_iff_norm.mp hx) hw

def HasDiscSeries (p : ℂ_[q]⟦X⟧) (F : ℂ_[q] → ℂ_[q]) : Prop :=
  ∀ w : ℂ_[q], ‖w‖ ≤ (q : ℝ)⁻¹ → HasSum (fun n => coeff n p * w ^ n) (F w)

variable {p p' : ℂ_[q]⟦X⟧} {F F' : ℂ_[q] → ℂ_[q]} {w x y : ℂ_[q]}

theorem hasDiscSeries_of_tendsto (h : Tendsto (fun n => ‖coeff n p‖ * (q : ℝ)⁻¹ ^ n) atTop (𝓝 0)) :
    HasDiscSeries p fun w => ∑' n, coeff n p * w ^ n := fun w hw => by
  refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_).hasSum
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (fun n => ?_) h
  rw [norm_mul, norm_pow]; gcongr

theorem hasDiscSeries_const (c : ℂ_[q]) : HasDiscSeries (C c) fun _ => c := fun w _ => by
  simpa using hasSum_single (f := fun n => coeff n (C c) * w ^ n) 0 fun n hn => by simp [coeff_C, hn]

theorem hasDiscSeries_id : HasDiscSeries (X : ℂ_[q]⟦X⟧) fun w => w := fun w _ => by
  simpa using hasSum_single (f := fun n => coeff n X * w ^ n) 1 fun n hn => by simp [coeff_X, hn]

namespace HasDiscSeries

theorem congr (h : HasDiscSeries p F) (he : ∀ w, ‖w‖ ≤ (q : ℝ)⁻¹ → F w = F' w) :
    HasDiscSeries p F' := fun w hw => he w hw ▸ h w hw

theorem apply_eq (h : HasDiscSeries p F) (h' : HasDiscSeries p F') (hw : ‖w‖ ≤ (q : ℝ)⁻¹) :
    F w = F' w := (h w hw).unique (h' w hw)

theorem apply_zero (h : HasDiscSeries p F) : F 0 = constantCoeff p := by
  simpa using (h 0 norm_zero_le_radius).unique (hasSum_single 0 fun n hn => by simp [hn])

theorem tendsto (h : HasDiscSeries p F) :
    Tendsto (fun n => ‖coeff n p‖ * (q : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
  simpa only [norm_mul, norm_pow, norm_prime, norm_zero] using
    (h q norm_prime.le).summable.tendsto_atTop_zero.norm

theorem add (h : HasDiscSeries p F) (h' : HasDiscSeries p' F') :
    HasDiscSeries (p + p') fun w => F w + F' w := fun w hw => by
  simpa only [map_add, add_mul] using (h w hw).add (h' w hw)

theorem sub (h : HasDiscSeries p F) (h' : HasDiscSeries p' F') :
    HasDiscSeries (p - p') fun w => F w - F' w := fun w hw => by
  simpa only [map_sub, sub_mul] using (h w hw).sub (h' w hw)

theorem mul (h : HasDiscSeries p F) (h' : HasDiscSeries p' F') :
    HasDiscSeries (p * p') fun w => F w * F' w := fun w hw => by
  have : NonarchimedeanRing ℂ_[q] := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  have H := (h w hw).mul_of_nonarchimedean (h' w hw)
  refine (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr H).sigma fun n => ?_
  rw [coeff_mul, Finset.sum_mul, ← Finset.sum_coe_sort]
  refine (hasSum_fintype _).congr_fun ?_
  rintro ⟨⟨a, b⟩, hab⟩
  obtain rfl : a + b = n := by simpa using hab
  change coeff a p * w ^ a * (coeff b p' * w ^ b) = coeff a p * coeff b p' * w ^ (a + b)
  ring

theorem const_mul (h : HasDiscSeries p F) (c : ℂ_[q]) : HasDiscSeries (C c * p) fun w => c * F w :=
  (hasDiscSeries_const c).mul h

theorem pow (h : HasDiscSeries p F) (n : ℕ) : HasDiscSeries (p ^ n) fun w => F w ^ n := by
  induction n with
  | zero => simpa using hasDiscSeries_const (1 : ℂ_[q])
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem hasFPowerSeriesAt (h : HasDiscSeries p F) :
    HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ_[q] fun n => coeff n p) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [eventually_mem_disc norm_zero_le_radius] with w hw
  simpa [mul_comm] using h w hw

theorem eq_of_eventuallyEq (h : HasDiscSeries p F) (h' : HasDiscSeries p' F') (he : F =ᶠ[𝓝 0] F') :
    p = p' :=
  PowerSeries.ext (congrFun (FormalMultilinearSeries.ofScalars_series_injective _ _
    (h.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually h'.hasFPowerSeriesAt he)))

theorem unique (h : HasDiscSeries p F) (h' : HasDiscSeries p' F) : p = p' :=
  h.eq_of_eventuallyEq h' .rfl

theorem tendsto_shift (h : HasDiscSeries p F) (m : ℕ) :
    Tendsto (fun n => ‖coeff (n + m) p‖ * (q : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
  simpa only [Function.comp_def, zero_div, pow_add, ← mul_assoc,
    mul_div_cancel_right₀ _ (pow_pos (radius_pos (q := q)) m).ne'] using
    (h.tendsto.comp (tendsto_add_atTop_nat m)).div_const ((q : ℝ)⁻¹ ^ m)

theorem norm_remainder_le (h : HasDiscSeries p F) (h' : HasDiscSeries (derivative p) F') {B : ℝ}
    (hB : ∀ n, ‖coeff (n + 2) p‖ * (q : ℝ)⁻¹ ^ n ≤ B) (hx : ‖x‖ ≤ (q : ℝ)⁻¹) (hy : ‖y‖ ≤ (q : ℝ)⁻¹) :
    ‖F x - F y - (x - y) * F' y‖ ≤ B * ‖x - y‖ ^ 2 := by
  have H := ((hasSum_nat_add_iff' 2).mpr ((h x hx).sub (h y hy))).sub
    (((hasSum_nat_add_iff' 1).mpr (h' y hy)).mul_left (x - y))
  refine le_of_eq_of_le (congrArg _ ?_) (norm_le_of_hasSum H fun n => ?_)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_derivative]
    push_cast; ring
  · calc _ = ‖coeff (n + 2) p * (x ^ (n + 2) - y ^ (n + 2) - (n + 2) * y ^ (n + 1) * (x - y))‖ := by
          congr 1; rw [coeff_derivative]; push_cast; ring
      _ ≤ _ := norm_mul_le_of_le le_rfl (norm_pow_remainder_le hx hy n)
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact hB n

theorem hasDerivAt (h : HasDiscSeries p F) (h' : HasDiscSeries (derivative p) F')
    (hw : ‖w‖ ≤ (q : ℝ)⁻¹) : HasDerivAt F (F' w) w := by
  obtain ⟨B, hB⟩ := (h.tendsto_shift 2).bddAbove_range
  rw [hasDerivAt_iff_isLittleO]
  refine (Asymptotics.IsBigO.of_bound B ?_).trans_isLittleO
    (Asymptotics.isLittleO_pow_sub_sub w one_lt_two)
  filter_upwards [eventually_mem_disc hw] with x hx
  simpa using h.norm_remainder_le h' (fun n => hB ⟨n, rfl⟩) hx hw

theorem derivative_eq (h : HasDiscSeries p F) (h' : HasDiscSeries p' F')
    (hd : ∀ w, ‖w‖ ≤ (q : ℝ)⁻¹ → HasDerivAt F (F' w) w) : derivative p = p' := by
  have H := hasDiscSeries_of_tendsto (p := derivative p) <|
    squeeze_zero (fun n => by positivity) (fun n => by
      gcongr
      rw [coeff_derivative, mul_comm, ← Nat.cast_succ]
      exact norm_mul_le_bound (IsUltrametricDist.norm_natCast_le_one _ _) le_rfl) (h.tendsto_shift 1)
  exact (H.congr fun w hw => (h.hasDerivAt H hw).unique (hd w hw)).unique h'

end HasDiscSeries

end MainClauses.AnabelianReciprocity.ProP.Seeds.Symmetry
