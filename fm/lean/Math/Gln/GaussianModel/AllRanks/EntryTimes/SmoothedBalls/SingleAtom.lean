import Gln.GaussianModel.AllRanks.EntryTimes.SmoothedBalls.ApproximateValues
import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.Richardson

noncomputable section

namespace Grand.Entry

open MeasureTheory Set Real
open BallForms (gauss)
open scoped SchwartzMap

variable {n : ℕ} {c : Chain n} {q : Matrix (Fin n) (Fin n) ℝ} {w s : ℝ}

def lack (s : ℝ) : ℝ := 1 - exp (-π * exp (-s) ^ 2)

theorem lack_nonneg (s) : 0 ≤ lack s := by simp [lack]; positivity
theorem lack_le_one (s) : lack s ≤ 1 := sub_le_self _ (exp_nonneg _)
theorem lack_le_sq (s) : lack s ≤ π * exp (-s) ^ 2 := by unfold lack; linarith [add_one_le_exp (-π * exp (-s) ^ 2)]
theorem lack_le (h : 0 ≤ s) : lack s ≤ π * exp (-s) := by grw [lack_le_sq, pow_le_of_le_one (exp_nonneg _) (by simpa) two_ne_zero]

theorem exists_hasTotal_lack {g : ℝ → ℝ} {K : ℝ} (hg : Continuous g) (le : ∀ s, |g s| ≤ 1) (h : ∀ s, |g s - 1| ≤ K * exp s) :
    ∃ T, HasTotal (fun s => lack s * g s) 1 T := by
  refine exists_hasTotal (K := K + 1) (K' := π) (by unfold lack; fun_prop) (fun s l => ?_) fun s l => ?_
  · have : -π * exp (-s) ^ 2 ≤ s := by nlinarith [add_one_le_exp (-s), pi_gt_three, sq_nonneg (exp (-s))]
    grw [show lack s * g s - 1 = g s - 1 - exp (-π * exp (-s) ^ 2) * g s by unfold lack; ring, abs_sub, h, abs_mul, le, abs_exp, this]
    linarith
  · grw [abs_mul, le, abs_of_nonneg (lack_nonneg s), lack_le l.le, mul_one]

def lag (q : Matrix (Fin n) (Fin n) ℝ) (w : ℝ) : ℝ := ∫ s, (lack s * (∫ v, round _ w (exp s • v) ∂gauss q) - (Iic 0).indicator 1 s)

theorem single_eq (w τ) : single c w τ = τ + c.z * lag (blur c τ) w := rfl

theorem hasTotal_singleAtomIntegral (h : q.PosSemidef) (hw : 0 < w) : HasTotal (fun s => lack s * ∫ v, round _ w (exp s • v) ∂gauss q) 1 (lag q w) := by
  have b := isBump_round (E := Euc (Fin n)) hw
  obtain ⟨C, -, H⟩ := exists_mean_sub_le (round (Euc (Fin n)) w)
  obtain ⟨T, hT⟩ := exists_hasTotal_lack (g := fun s => ∫ v, round _ w (exp s • v) ∂gauss q) (K := C * √q.trace)
    (continuous_of_dominated (fun _ => Continuous.aestronglyMeasurable (by fun_prop)) (fun _ => .of_forall fun _ => b.abs_le _) (integrable_const 1)
      (.of_forall fun _ => by fun_prop)) (fun s => (abs_of_nonneg (integral_nonneg fun _ => b.nonneg _)).trans_le (b.mean_le_one ..))
    fun s => (b.zero ▸ H h (exp_nonneg s)).trans_eq (by ring)
  exact ⟨hT.1, by simp [lag]⟩

theorem hasTotal_single (p : 0 < c.z) (hw : 0 < w) (τ) :
    HasTotal (fun r => lack ((r - τ) / c.z) * ∫ v, round _ w v ∂gauss (blur c r)) 1 (single c w τ) :=
  ((hasTotal_singleAtomIntegral (blur_nonneg c τ) hw).comp p τ).congr (fun r => by rw [integral_blur (round _ w).continuous r τ]) rfl (by simp [single_eq])

theorem single_le (hw : 0 < w) (τ) : single c w τ ≤ τ + 2 * c.z := by
  have le (s) := mul_le_of_le_one_right (lack_nonneg s) ((isBump_round hw).mean_le_one (exp s • ·) (blur c τ))
  have := (hasTotal_singleAtomIntegral (blur_nonneg c τ) hw).le (τ := 1) (K := 1) (hasTotal_step 1) one_half_pos
    (fun s l => by grw [le, lack_le_one]; simp [l, exp_nonneg]) fun s l => by
      grw [le, lack_le_sq, show π ≤ exp 1 ^ 2 by nlinarith [exp_one_gt_d9, pi_le_four], indicator_of_notMem (by simpa)]
      simp only [sq, ← exp_add]
      exact le_of_eq (by ring_nf)
  rw [single_eq]
  nlinarith [c.z_nonneg]

theorem lack_sub_log {a : ℝ} (h : 0 < a) (s) : lack (s - log a) = 1 - exp (-π * (a * exp (-s)) ^ 2) := by
  rw [lack, neg_sub, sub_eq_add_neg (log a), exp_add, exp_log h]

theorem exists_sum_lack_le {K : ℕ} (hK : K ≠ 0) :
    ∃ C ≥ 0, ∀ s, |∑ j ∈ Finset.range (K + 1), extra K j * lack (s - log (j + 1))| * exp s ^ K ≤ C * exp (-|s|) := by
  let b : ContDiffBump (0 : ℝ) := ⟨K + 1, K + 2, by positivity, by simp⟩
  let f : 𝓢(ℝ, ℝ) := (b.hasCompactSupport.mul_right (f' := fun x => 1 - exp (-π * x ^ 2))).toSchwartzMap (b.contDiff.mul (by fun_prop))
  have hf (x) : f x = b x * (1 - exp (-π * x ^ 2)) := rfl
  refine ⟨max (∑ j ∈ Finset.range (K + 1), |extra K j|) (SchwartzMap.seminorm ℝ 0 (K + 1) f), by positivity, fun s => ?_⟩
  obtain l | l := le_total s 0
  · grw [abs_of_nonpos l, neg_neg, ← le_max_left, pow_le_of_le_one (exp_nonneg _) (by simpa) hK, Finset.abs_sum_le_sum_abs]
    gcongr (∑ _ ∈ _, ?_) * _
    grw [abs_mul, abs_of_nonneg (lack_nonneg _), lack_le_one, mul_one]
  have := extrapolate K f (exp (-s))
  rw [show f 0 = 0 by simp [hf], sub_zero, Finset.sum_congr rfl (g := fun j => extra K j * lack (s - log (j + 1))) fun j m => ?_] at this
  · grw [this, ← le_max_right, abs_of_nonneg l, norm_of_nonneg (exp_nonneg _), exp_neg, inv_pow]
    exact le_of_eq (by field_simp; ring)
  rw [hf, lack_sub_log (by positivity), b.one_of_mem_closedBall, one_mul, smul_eq_mul]
  grw [mem_closedBall_zero_iff, smul_eq_mul, norm_of_nonneg (by positivity), ← l, Finset.mem_range_succ_iff.1 m]
  simp [b]

variable (n) in
theorem exists_sum_singleAtomIntegral_le (K : ℕ) : ∃ c₀ C : ℝ, ∀ {q : Matrix (Fin n) (Fin n) ℝ} {w : ℝ}, q.PosSemidef → 0 < w →
    |∑ j ∈ Finset.range (K + 1 + 1), extra (K + 1) j * ∑ i ∈ Finset.range (K + 1), extra K i * lag q (w / ((j + 1) * (i + 1))) - c₀| ≤
      C * (√q.trace / w) ^ (K + 1) := by
  obtain ⟨T, hT⟩ := exists_hasTotal_lack (g := fun _ => 1) (K := 0) continuous_const (by simp) (by simp)
  obtain ⟨C₁, h₁, H₁⟩ := exists_sum_lack_le K.add_one_ne_zero
  obtain ⟨C₂, h₂, H₂⟩ := exists_abs_integral_le n (K + 1)
  have H₃ := extrapolate K (round (Euc (Fin n)) 1)
  have h₃ := apply_nonneg (SchwartzMap.seminorm ℝ 0 (K + 1)) (round (Euc (Fin n)) 1)
  generalize SchwartzMap.seminorm ℝ 0 (K + 1) (round (Euc (Fin n)) 1) = C₃ at h₃ H₃
  refine ⟨T, C₁ * C₂ * C₃ * 2, fun {q w} h hw => ?_⟩
  let B (i : ℕ) (s : ℝ) := ∫ v, round _ 1 (((i : ℝ) + 1) • (exp s / w) • v) ∂gauss q
  have one (j i : ℕ) : HasTotal (fun s => lack (s - log (j + 1)) * (B i s - 1)) 0 (lag q (w / ((j + 1) * (i + 1))) - T) := by
    have p : 0 < w / ((j + 1) * (i + 1)) := by positivity
    refine (((hasTotal_singleAtomIntegral h p).sub hT).comp one_pos (log (j + 1))).congr (fun s => ?_) (by simp) (by simp)
    simp only [div_one, ← mul_sub, B, round_apply p.ne', smul_smul, exp_sub, exp_log j.cast_add_one_pos]
    field_simp
  have all := HasTotal.sum (Finset.range (K + 1 + 1)) fun j => (HasTotal.sum (Finset.range (K + 1)) fun i => (one j i).mul (extra K i)).mul (extra (K + 1) j)
  simp only [mul_left_comm (extra K _), ← Finset.mul_sum] at all
  simp only [← mul_assoc, ← Finset.sum_mul] at all
  simp only [mul_sub (extra _ _), Finset.sum_sub_distrib, ← Finset.sum_mul, sum_extra, one_mul] at all
  have le (s) : |(∑ j ∈ Finset.range (K + 1 + 1), extra (K + 1) j * lack (s - log (j + 1))) * (∑ i ∈ Finset.range (K + 1), extra K i * B i s - 1)| ≤
      C₁ * C₂ * C₃ * (√q.trace / w) ^ (K + 1) * exp (-|s - 0| / 1) := by
    have := H₂ (K := C₃ * (exp s / w) ^ (K + 1)) h (by positivity) fun v => (H₃ ((exp s / w) • v)).trans_eq
      (by rw [norm_smul, norm_of_nonneg (by positivity), mul_pow, mul_assoc])
    have i (i : ℕ) (_ : i ∈ Finset.range (K + 1)) := (integrable_gauss (round _ 1) (g := fun v => ((i : ℝ) + 1) • (exp s / w) • v) (by fun_prop) q).const_mul (extra K i)
    rw [integral_sub (integrable_finsetSum _ i) (integrable_const _), integral_finsetSum _ i] at this
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul, (isBump_round one_pos).zero] at this
    grw [abs_mul, this, sub_zero, div_one]
    linear_combination C₂ * C₃ * (√q.trace / w) ^ (K + 1) * H₁ s
  have up := all.mono ((hasTotal_peak one_pos 0).mul _) (by simp) fun s => le_of_abs_le (le s)
  have low := ((hasTotal_peak one_pos 0).mul _).mono all (by simp) fun s => (neg_mul ..).trans_le (neg_le_of_abs_le (le s))
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem richardson_extrapolation_single_atom (n K : ℕ) : ∃ (m : ℕ) (a s : Fin m → ℝ) (c₀ C : ℝ), ∑ i, a i = 1 ∧ (∀ i, 1 ≤ s i) ∧ ∀ (c : Chain n) (w τ : ℝ), 0 < w →
    |∑ i, a i * single c (s i * w) τ - τ - c₀ * c.z| ≤ C * c.z * (spread c τ / w) ^ (K + 1) := by
  obtain ⟨c₀, C, H⟩ := exists_sum_singleAtomIntegral_le n K
  let e := (finProdFinEquiv (m := K + 1 + 1) (n := K + 1)).symm
  have sum (F : ℕ → ℕ → ℝ) : ∑ k, extra (K + 1) (e k).1 * extra K (e k).2 * F (e k).1 (e k).2 =
      ∑ j ∈ Finset.range (K + 1 + 1), extra (K + 1) j * ∑ i ∈ Finset.range (K + 1), extra K i * F j i := by
    rw [e.sum_comp fun p => extra (K + 1) p.1 * extra K p.2 * F p.1 p.2]
    simp only [Fintype.sum_prod_type, Finset.sum_range, Finset.mul_sum, mul_assoc]
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (K + 1 + 1) * (K + 1) := ⟨_, rfl⟩
  refine ⟨_, fun k => extra (K + 1) (e k).1 * extra K (e k).2, fun k => W / (((e k).1 + 1) * ((e k).2 + 1)), c₀, C / W ^ (K + 1),
    by simpa only [mul_one, sum_extra] using sum fun _ _ => 1, fun k => ?_, fun c w τ hw => ?_⟩
  · rw [one_le_div (by positivity), hW]
    exact_mod_cast Nat.mul_le_mul (e k).1.2 (e k).2.2
  have := mul_le_mul_of_nonneg_left (H (w := W * w) (blur_nonneg c τ) (by rw [hW]; positivity)) (abs_nonneg c.z)
  rw [← abs_mul, abs_of_nonneg c.z_nonneg, ← spread] at this
  rw [sum fun j i => single c (W / ((j + 1) * (i + 1)) * w) τ]
  simp only [single_eq, mul_add (extra _ _), Finset.sum_add_distrib, ← Finset.sum_mul, sum_extra, mul_left_comm _ c.z, ← Finset.mul_sum, div_mul_eq_mul_div W]
  exact le_of_eq_of_le (congrArg _ (by ring)) (this.trans_eq (by ring))

end Grand.Entry
