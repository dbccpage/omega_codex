import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Parameters
later_mathlib

open Set MeasureTheory Real ModP ModP.DigitProfile
open scoped NNReal

noncomputable section

theorem Frullani.mul_log_two_sub_le_integral {φ : ℝ → ℝ} (hφ : LocallyIntegrableOn φ (Ioi 0))
    {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b) (nonneg : 0 ≤ B)
    (low : ∀ x ∈ Ioc a (2 * a), |φ x| ≤ B) (high : ∀ x ∈ Ioc b (2 * b), φ x = A) :
    A * log 2 - B ≤ ∫ x in a..b, x⁻¹ * (φ (2 * x) - φ x) := by
  have integrable {a b : ℝ} := intervalIntegrable_inv_smul (a := a) (b := b) hφ
  have ends : ∫ x in a..b, x⁻¹ • (φ (2 * x) - φ x) =
      (∫ x in b..2 * b, x⁻¹ • φ x) - ∫ x in a..2 * a, x⁻¹ • φ x := by
    simp only [smul_sub]
    rw [intervalIntegral.integral_sub (intervalIntegrable_inv_smul_comp_mul hφ ha hb two_pos)
      (integrable ha hb), integral_comp_mul_inv_smul two_ne_zero,
      intervalIntegral.integral_interval_sub_interval_comm']
    all_goals apply integrable <;> positivity
  have upper : ∫ x in b..2 * b, x⁻¹ * φ x = log 2 * A := by
    simpa [hb.ne', sub_eq_zero] using
      norm_integral_inv_smul_sub_le hφ hb (mul_pos two_pos hb) (V := A) le_rfl
      (by simpa [uIoc_of_le (show b ≤ 2 * b by linarith), sub_eq_zero] using high)
  have lower : |∫ x in a..2 * a, x⁻¹ * φ x| ≤ B * log 2 := by
    simpa [ha.ne', abs_of_pos (log_pos one_lt_two)] using
      norm_integral_inv_smul_sub_le hφ ha (mul_pos two_pos ha) (V := 0) nonneg
      (by simpa [uIoc_of_le (show a ≤ 2 * a by linarith)] using low)
  simp only [smul_eq_mul] at ends
  nlinarith [le_of_abs_le lower, log_two_lt_d9]

theorem AddCircle.norm_coe_eq_of_abs_sub_mul_eq {p x d : ℝ} (pos : 0 < p) (z : ℤ)
    (eq : |x - z * p| = d) (near : d ≤ p / 2) : ‖(x : AddCircle p)‖ = d := by
  rw [← eq, ← (norm_coe_eq_abs_iff p pos.ne').2 (by rwa [abs_of_pos pos, eq])]
  simp [← zsmul_eq_mul, coe_period]

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {S : HeightBoundParameters L}

def share : Fin 4 → ℝ≥0 := ![3⁻¹, 3⁻¹, 3⁻¹, 1]

theorem sum_share_eq_two : ∑ v, (share v : ℝ) = 2 := by
  simp [share, Fin.sum_univ_four]
  norm_num

theorem share_le_one (v) : share v ≤ 1 := by fin_cases v <;> simp [share, inv_le_one₀]

def shiftedLineWeights (τ : Fin 4 → ℝ≥0) : Fin 4 → ℝ≥0 := ![1 - τ 0, 1 - τ 1, 1 - τ 2, 1 + τ 3]

structure Probe (S : HeightBoundParameters L) where
  r : ℝ≥0
  le_r : S.leastWeight ≤ r
  r_le : 2 * r ≤ S.upperEnd

namespace Probe

variable (P : Probe S) {γ : Profile} {k : ℕ} {lo μ c : ℝ}

theorem r_pos : 0 < P.r := S.leastWeight_pos.trans_le P.le_r

abbrev index (μ : ℝ) : ℕ := ⌊P.r / μ / 2⌋₊

theorem abs_sub_index_mul_le (pos : 0 < μ) : |P.r - (2 * P.index μ + 1) * μ| ≤ μ := by
  have lower : P.index μ ≤ P.r / μ / 2 := Nat.floor_le (by positivity)
  have upper : P.r / μ / 2 < P.index μ + 1 := Nat.lt_floor_add_one _
  field_simp at lower upper
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem toNNReal_div_le_one (m : ℕ) : ((μ - 2 * |P.r - (2 * m + 1) * μ|) / P.r).toNNReal ≤ 1 := by
  refine toNNReal_le_one.2 (div_le_one_of_le₀ ?_ P.r.2)
  obtain small | large := le_total μ P.r
  · linarith [abs_nonneg (P.r - (2 * m + 1) * μ)]
  · linarith [neg_le_abs (P.r - (2 * m + 1) * μ), mul_nonneg m.cast_nonneg (large.trans' P.r.2)]

def density : Profile :=
  .ofLE _ (by fun_prop) 1 1 fun μ => (P.toNNReal_div_le_one (μ := μ) (P.index μ)).trans (by simp)

theorem mul_density (μ : ℝ) :
    P.r * P.density μ = max (μ - 2 * |P.r - (2 * P.index μ + 1) * μ|) 0 :=
  (mul_max_of_nonneg _ _ P.r.2).trans (by simp [mul_div_cancel₀, P.r_pos.ne'])

theorem mul_density_div (pos : 0 < μ) :
    P.r * P.density μ / μ = max (1 - 2 * |P.r / μ - (2 * P.index μ + 1)|) 0 := by
  rw [mul_density, ← max_div_div_right pos.le, zero_div, sub_div, div_self pos.ne',
    div_sub' pos.ne', abs_div, abs_of_pos pos, mul_div_assoc, mul_comm μ]

theorem coe_density_eq (le : 2 * P.r ≤ 5 * μ) :
    P.density μ = max 0 (min (3 * μ / P.r - 2) (2 - μ / P.r)) := by
  have r_pos : (0 : ℝ) < P.r := P.r_pos
  have pos : 0 < μ := by linarith
  have tent : P.r * P.density μ = max 0 (min (3 * μ - 2 * P.r) (2 * P.r - μ)) := by
    have near := P.abs_sub_index_mul_le pos
    rw [mul_density]
    generalize P.index μ = m at near
    obtain rfl | one_le := m.eq_zero_or_pos
    ·
      grind [abs]
    ·
      have three_le : 3 * μ ≤ (2 * m + 1) * μ :=
        mul_le_mul_of_nonneg_right (mod_cast by omega) pos.le
      have two_le : 2 * μ ≤ P.r := by linarith [neg_le_of_abs_le near]
      have far : μ / 2 ≤ |P.r - (2 * m + 1) * μ| := le_abs.2 (.inr (by linarith))
      grind only [max_def, min_def]
  rw [eq_div_of_mul_eq r_pos.ne' ((mul_comm ..).trans tent), ← max_div_div_right r_pos.le,
    ← min_div_div_right r_pos.le]
  simp [sub_div, r_pos.ne']

theorem pow_mul_density (pos : 0 < μ) (hk : k ≤ 1) : μ ^ k * (P.r * P.density μ) =
    ‖((P.r : ℝ) : AddCircle (2 * μ))‖ ^ (k + 1) - ‖((P.r : ℝ) : AddCircle μ)‖ ^ (k + 1) := by
  have d_le := P.abs_sub_index_mul_le pos
  rw [mul_density]
  generalize P.index μ = m at d_le
  generalize (P.r : ℝ) = r at d_le
  set d := |r - (2 * m + 1) * μ| with d_eq
  obtain ⟨j, even⟩ : ∃ j : ℤ, |r - j * (2 * μ)| = μ - d := by
    obtain below | above := le_total r ((2 * m + 1) * μ)
    · exact ⟨m, by push_cast; grind⟩
    · exact ⟨m + 1, by push_cast; grind⟩
  have double : ‖(r : AddCircle (2 * μ))‖ = μ - d :=
    AddCircle.norm_coe_eq_of_abs_sub_mul_eq (by positivity) j even (by grind)
  obtain near | far := le_total d (μ / 2)
  · have odd : ‖(r : AddCircle μ)‖ = d :=
      AddCircle.norm_coe_eq_of_abs_sub_mul_eq pos (2 * m + 1) (by simp [d]) near
    rw [double, odd, max_eq_left (by linarith)]
    interval_cases k <;> ring
  · have same : ‖(r : AddCircle μ)‖ = μ - d :=
      AddCircle.norm_coe_eq_of_abs_sub_mul_eq pos (j * 2) (by simpa [mul_assoc] using even)
        (by linarith)
    rw [double, same, max_eq_right (by linarith), sub_self, mul_zero]

def gain (γ : Profile) : ℝ := logInner (onLowDigits 1 γ) (onAllDigits P.density)

def IsDestabilizing (m : ℕ) (τ : Fin 4 → ℝ≥0) (μ ρ : ℝ) : Prop :=
  (4 * m + 1) * μ + P.r * (2 + τ 3 + ρ) ≤ ∑ v, min (P.r * shiftedLineWeights τ v : ℝ) ((2 * m + 1) * μ)

theorem isDestabilizing_of_density_ne_zero (ne : P.density μ ≠ 0) :
    P.IsDestabilizing (P.index μ) 0 μ (P.density μ) := by
  let y : ℝ := (2 * P.index μ + 1) * μ
  have pos : (0 : ℝ) < P.r * P.density μ := by positivity [P.r_pos]
  have value : P.r * P.density μ = μ - 2 * |P.r - y| :=
    (P.mul_density μ).trans (max_eq_left_of_lt (by simpa [mul_density] using pos))
  refine le_of_eq ?_
  calc _ = 2 * (P.r + y - |P.r - y|) := by linear_combination (norm := (simp [y]; ring)) value
    _ = 4 * min (P.r : ℝ) y := by grind [abs]
    _ = _ := by
        simp [shiftedLineWeights, Fin.sum_univ_four, y]
        ring

theorem exists_trade (lo hi : ℝ) : ∃ τ ≤ share, ∃ ρ : ℝ≥0, ∑ v, τ v + ρ = 1 ∧ ∀ μ ∈ Icc lo hi,
    (ρ ≠ 0 → P.IsDestabilizing 0 τ μ ρ) ∧
      (2 * P.r ≤ 5 * μ → P.density μ ≤ ρ + 4 * ((hi - lo) / P.r)) := by
  have pos : (0 : ℝ) < P.r := P.r_pos
  let a := (1 - lo / P.r).toNNReal
  let b := (hi / P.r - 1).toNNReal
  have tent (μ) (mem : μ ∈ Icc lo hi) (le : 2 * P.r ≤ 5 * μ) :
      P.density μ ≤ (1 - (3 * a + b) : ℝ≥0) + 4 * ((hi - lo) / P.r) := by
    obtain ⟨left, right⟩ : μ / P.r ∈ Icc (lo / P.r) (hi / P.r) := ⟨by grw [mem.1], by grw [mem.2]⟩
    have parts : P.density μ = max (1 - (3 * max (1 - μ / P.r) 0 + max (μ / P.r - 1) 0)) 0 := by
      rw [P.coe_density_eq le, mul_div_assoc]
      grind
    push_cast [parts, a, b, NNReal.coe_sub_def, Real.coe_toNNReal', sub_div]
    grind only [max_def]
  obtain large | small := le_total 1 (3 * a + b)
  ·
    exact ⟨![0, 0, 0, 1], by simp [Pi.le_def, Fin.forall_fin_succ, share], 0,
      by simp [Fin.sum_univ_four], fun μ mem => ⟨by simp, tsub_eq_zero_of_le large ▸ tent μ mem⟩⟩
  have a_le : a ≤ 3⁻¹ := by rify at small ⊢; linarith [b.coe_nonneg]
  refine ⟨![a, a, a, b], ?_, 1 - (3 * a + b), ?_, fun μ mem => ⟨fun _ => ?_, tent μ mem⟩⟩
  · simp [Pi.le_def, Fin.forall_fin_succ, share, a_le, le_add_self.trans small]
  · rw [← add_tsub_cancel_of_le small]
    simp [Fin.sum_univ_four]
    ring
  have low : P.r * (1 - a) ≤ μ := by
    grw [← le_div_iff₀' pos, ← mem.1, ← Real.le_coe_toNNReal, sub_sub_cancel]
  have high : μ ≤ P.r * (1 + b) := by
    grw [← div_le_iff₀' pos, mem.2, ← Real.le_coe_toNNReal, add_sub_cancel]
  have degree := calc μ + P.r * (2 + b + (1 - (3 * a + b)))
    _ = P.r * (1 - a) + P.r * (1 - a) + P.r * (1 - a) + μ := by ring
    _ = ∑ v, min (P.r * shiftedLineWeights ![a, a, a, b] v : ℝ) μ := by
        simp [shiftedLineWeights, Fin.sum_univ_four, a_le.trans (share_le_one 0), low, high]
  simpa [IsDestabilizing, small] using degree.le

omit P in
theorem _root_.HeightUpperBound.logInner_onLowDigits
    (compact : (onLowDigits k γ).IsCompactlySupported) (b : DigitProfile) :
    logInner (onLowDigits k γ) b = ∫ μ in Ioi (0 : ℝ), (∑ j ∈ .range k, (b j μ : ℝ)) * γ μ / μ := by
  rw [logInner, integral_logMeasure_eq_integral_sum_range (compact.integrable_mul _)
    (n := k) fun _ le _ => by simp [le.not_gt]]
  simp +contextual [Finset.mul_sum, mul_comm, Finset.sum_congr rfl]

omit P in
theorem _root_.HeightUpperBound.logInner_onLowDigits_le
    (compact : (onLowDigits k γ).IsCompactlySupported)
    {b b' : DigitProfile} (le : ∀ μ, γ μ ≠ 0 → ∑ j ∈ .range k, b j μ ≤ ∑ j ∈ .range k, b' j μ) :
    logInner (onLowDigits k γ) b ≤ logInner (onLowDigits k γ) b' := by
  have piled (b) : logInner (onLowDigits k γ) b =
      logInner (onLowDigits k γ) (onLowDigits 1 (∑ j ∈ .range k, b j)) := by
    cases k <;> simp [logInner_onLowDigits compact, DFunLike.ite_apply, apply_ite NNReal.toReal]
  rw [piled b, piled b']
  refine compact.logInner_le_logInner fun j μ => ?_
  by_cases zero : γ μ = 0
  · simp [DFunLike.ite_apply, zero]
  · cases j <;> simp [mul_le_mul_right (le μ zero)]

theorem le_gain_of_eq_pow (hlo : lo ∈ Ioc 0 (S.upperEnd : ℝ)) (hk : k ≤ 1) (hc : 0 ≤ c)
    (eq : ∀ μ, γ μ = if μ ∈ Ioc lo S.upperEnd then c * μ ^ k else 0) :
    c * (P.r ^ k * log 2 - lo ^ (k + 1) / P.r) ≤ P.gain γ := by
  obtain ⟨lo_pos, lo_le⟩ := hlo
  let hi : ℝ := S.upperEnd
  have r_le : 2 * P.r ≤ hi := P.r_le
  let f (p : ℝ) := ‖((P.r : ℝ) : AddCircle p)‖
  let φ (p : ℝ) := f p ^ (k + 1)
  have integrable : LocallyIntegrable φ := by
    refine (locallyIntegrable_const (‖(P.r : ℝ)‖ ^ (k + 1))).mono ?_ (.of_forall fun p => ?_)
    · simp only [φ, f, AddCircle.norm_eq, round_eq]
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · simp only [φ, f, norm_pow, norm_norm]
      grw [QuotientAddGroup.norm_mk_le_norm]
  have low (p) (mem : p ∈ Ioc lo (2 * lo)) : |φ p| ≤ lo ^ (k + 1) := by
    have f_le : f p ≤ lo := (AddCircle.norm_le_half_period p (by grind)).trans (by grind)
    grw [abs_pow, abs_norm]
    gcongr
  have high (p) (mem : p ∈ Ioc hi (2 * hi)) : φ p = P.r ^ (k + 1) := by
    have f_eq : f p = P.r :=
      AddCircle.norm_coe_eq_of_abs_sub_mul_eq (by grind) 0 (by simp) (by grind)
    simp only [φ, f_eq]
  have gain_eq : P.gain γ = ∫ μ in Ioc lo hi, P.density μ * γ μ / μ := by
    have off (μ) (ne : μ ∉ Ioc lo hi) : γ μ = 0 := mod_cast (eq μ).trans (if_neg ne)
    have compact : (onLowDigits 1 γ).IsCompactlySupported :=
      ⟨1, lo, lo_pos, hi, fun j μ => by
        simpa +contextual [DFunLike.ite_apply] using fun _ => not_imp_comm.1 (off μ)⟩
    simpa [gain, logInner_onLowDigits compact] using
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (s := Ioc lo hi) (by grind)
        fun μ mem => by simp [off μ mem.2]
  calc _ = c / P.r * (P.r ^ (k + 1) * log 2 - lo ^ (k + 1)) := by field [P.r_pos.ne']
    _ ≤ c / P.r * ∫ μ in lo..hi, μ⁻¹ * (φ (2 * μ) - φ μ) := by
        grw [Frullani.mul_log_two_sub_le_integral (integrable.locallyIntegrableOn _) lo_pos
          (lo_pos.trans_le lo_le) (by positivity) low high]
    _ = P.gain γ := by
        rw [gain_eq, intervalIntegral.integral_of_le lo_le, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun μ mem => ?_
        simp only [eq, if_pos mem, φ, f, ← P.pow_mul_density (lo_pos.trans mem.1) hk]
        field [P.r_pos.ne']

open HeightBoundParameters in
theorem le_gain_linearProfile : P.r * log 2 * S.R - 3 * S.ϖ * S.n ≤ P.gain (S.linearProfile 0) := by
  have lo_pos := S.supportLowerEnd_pos
  have slope (μ) :
      S.linearProfile 0 μ = if μ ∈ Ioc S.supportLowerEnd S.upperEnd then S.R * μ ^ 1 else 0 := by
    simp only [linearProfile_apply, window_apply, S.n_pos, true_and]
    split_ifs with mem
    exacts [by simp [(lo_pos.trans mem.1).le], by simp]
  have lo_le := S.supportLowerEnd_le_upperEnd
  have truncation := calc S.R * (S.supportLowerEnd ^ 2 / P.r)
    _ ≤ S.R * (S.supportLowerEnd ^ 2 / S.leastWeight) := by
        grw [← P.le_r]
        exact S.leastWeight_pos
    _ = S.supportLowerEnd * S.n := by
        push_cast [leastWeight]
        field [show (S.w : ℝ) ≠ 0 from mod_cast by linarith [S.two_le_w]]
    _ ≤ S.upperEnd * S.n := by grw [lo_le]
    _ = 3 * S.ϖ * S.n := by simp
  have le_gain : S.R * (P.r * log 2 - S.supportLowerEnd ^ 2 / P.r) ≤
      P.gain (S.linearProfile 0) := by
    simpa using P.le_gain_of_eq_pow ⟨lo_pos, lo_le⟩ le_rfl (Nat.cast_nonneg _) slope
  linear_combination le_gain + truncation

end Probe

variable (P : ℕ → Probe S) (t : ℕ)

def halfSumDensity : Profile := (2⁻¹ : ℝ≥0) • ∑ s ∈ .range t, (P s).density

theorem halfSumDensity_apply (μ : ℝ) :
    halfSumDensity P t μ = (∑ s ∈ .range t, (P s).density μ) / 2 := by
  simp [halfSumDensity, field]

theorem logInner_halfSumDensity {a : DigitProfile} (compact : a.IsCompactlySupported) :
    logInner a (onLowDigits 1 (halfSumDensity P t)) = (∑ s ∈ .range t, (P s).gain (a 0)) / 2 := by
  replace compact : (onLowDigits 1 (a 0)).IsCompactlySupported :=
    compact.of_le fun j μ => by cases j <;> simp
  simp only [Probe.gain, logInner, ← integral_finsetSum _ fun _ _ => compact.integrable_mul _,
    ← integral_div]
  congr with ⟨_ | j, μ⟩ <;> simp [halfSumDensity_apply, ← Finset.mul_sum, mul_div_assoc]

end HeightUpperBound
