import Gln.ForMathlib.NumberTheory.Perron.Kernel

open Complex MeasureTheory Finset

namespace Science.Perron

private lemma continuous_cpow_line {x : ℝ} (hx : 0 < x) (σ : ℝ) : Continuous fun t : ℝ => (x : ℂ) ^ (σ + t * I : ℂ) :=
  Continuous.const_cpow (by fun_prop) (.inl (by exact_mod_cast hx.ne'))

lemma norm_cpow_line {x : ℝ} (hx : 0 < x) (σ t : ℝ) : ‖(x : ℂ) ^ (σ + t * I : ℂ)‖ = x ^ σ := by
  rw [norm_cpow_eq_rpow_re_of_pos hx]; simp

lemma norm_term_line (b : ℕ → ℂ) (σ t : ℝ) (n : ℕ) :
    ‖LSeries.term b (σ + t * I) n‖ = ‖LSeries.term b σ n‖ := by
  simp [LSeries.norm_term_eq]

lemma continuous_term_line (b : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    Continuous fun t : ℝ => LSeries.term b (σ + t * I) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    have h := continuous_cpow_line (x := n) (by positivity) σ
    refine Continuous.div continuous_const (by simpa using h) fun t => ?_
    simp [hn]

lemma continuous_LSeries_line {b : ℕ → ℂ} {σ : ℝ} (hb : LSeriesSummable b σ) :
    Continuous fun t : ℝ => LSeries b (σ + t * I) :=
  continuous_tsum (continuous_term_line b σ) hb.norm fun n t => (norm_term_line b σ t n).le

lemma norm_LSeries_line_le {b : ℕ → ℂ} {σ : ℝ} (hb : LSeriesSummable b σ) (t : ℝ) :
    ‖LSeries b (σ + t * I)‖ ≤ ∑' n, ‖LSeries.term b σ n‖ :=
  tsum_of_norm_bounded hb.norm.hasSum fun n => (norm_term_line b σ t n).le

lemma integrable_mul_kernel {σ x M : ℝ} (hσ : 1 / 2 ≤ σ) (hx : 0 < x) {H : ℝ → ℂ} (hH : Continuous H)
    (hM : ∀ t, ‖H t‖ ≤ M) :
    Integrable fun t : ℝ => (x : ℂ) ^ (σ + t * I : ℂ) * H t * (1 / ((σ + t * I) * (σ + t * I + 1))) := by
  refine (integrable_kernel hσ).bdd_mul (c := x ^ σ * M)
    ((continuous_cpow_line hx σ).mul hH).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [norm_mul, norm_cpow_line hx]
  gcongr; exact hM t

private lemma cpow_mul_term {x : ℝ} (hx : 0 < x) (b : ℕ → ℂ) (s : ℂ) {n : ℕ} (hn : n ≠ 0) :
    (x : ℂ) ^ s * LSeries.term b s n = b n * ((n / x : ℝ) : ℂ) ^ (-s) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv (n : ℝ), ofReal_mul,
    mul_cpow_ofReal_nonneg (by positivity) (by positivity), ofReal_inv, inv_cpow, cpow_neg, cpow_neg, inv_inv]
  · simp only [ofReal_natCast]; ring
  · rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm

theorem integral_LSeries_kernel {b : ℕ → ℂ} {σ x : ℝ} (hσ : 1 / 2 ≤ σ) (hb : LSeriesSummable b σ) (hx : 0 < x) :
    ∫ t : ℝ, (x : ℂ) ^ (σ + t * I : ℂ) * LSeries b (σ + t * I) * (1 / ((σ + t * I) * (σ + t * I + 1))) =
      2 * Real.pi * ∑ n ∈ Icc 1 ⌊x⌋₊, b n * (1 - n / x) := by
  have h := hasSum_integral_of_summable_integral_norm (μ := volume)
    (F := fun (n : ℕ) (t : ℝ) => (x : ℂ) ^ (σ + t * I : ℂ) * LSeries.term b (σ + t * I) n *
      (1 / ((σ + t * I) * (σ + t * I + 1))))
    (fun n => integrable_mul_kernel hσ hx (continuous_term_line b σ n) fun t => (norm_term_line b σ t n).le) ?_
  · simp only [tsum_mul_right, tsum_mul_left] at h
    refine h.unique ?_
    have e : ∀ n : ℕ, ∫ t : ℝ, (x : ℂ) ^ (σ + t * I : ℂ) * LSeries.term b (σ + t * I) n *
        (1 / ((σ + t * I) * (σ + t * I + 1))) =
        if n ∈ Icc 1 ⌊x⌋₊ then 2 * Real.pi * (b n * (1 - n / x)) else 0 := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      simp only [cpow_mul_term hx b _ hn, mul_assoc]
      rw [integral_const_mul, integral_cpow_kernel hσ (by positivity)]
      split_ifs with hm
      · rw [mem_Icc, Nat.le_floor_iff hx.le] at hm
        rw [max_eq_left (by rw [sub_nonneg, div_le_one hx]; exact hm.2)]
        push_cast; ring
      · have : x ≤ n := by
          by_contra h'
          exact hm (mem_Icc.2 ⟨Nat.pos_of_ne_zero hn, Nat.le_floor (not_le.1 h').le⟩)
        rw [max_eq_right (by rw [sub_nonpos, one_le_div hx]; exact this)]
        simp
    simp only [e]
    rw [mul_sum]
    have := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Icc 1 ⌊x⌋₊)
      (f := fun n : ℕ => if n ∈ Icc 1 ⌊x⌋₊ then 2 * Real.pi * (b n * (1 - n / x)) else 0) fun n hn => ite_eq_right hn
    rwa [sum_congr rfl fun n hn => ite_eq_left hn] at this
  · simp only [norm_mul, norm_cpow_line hx, norm_term_line, integral_const_mul]
    exact (hb.norm.mul_left _).mul_right _

private lemma integral_pole_kernel {σ x : ℝ} (hσ : 1 < σ) {ρ : ℂ} (h0 : 0 < ρ.re) (h : ρ.re ≤ 1) (hx : 1 ≤ x) :
    ∫ t : ℝ, (x : ℂ) ^ (σ + t * I : ℂ) * (1 / (σ + t * I - ρ)) * (1 / ((σ + t * I) * (σ + t * I + 1))) =
      2 * Real.pi * ((x : ℂ) ^ ρ / (ρ * (ρ + 1)) - 1 / ρ + 1 / ((ρ + 1) * x)) := by
  have hx0 : 0 < x := by linarith
  have e : ∀ s : ℂ, ((x⁻¹ : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s := fun s => by
    rw [ofReal_inv, inv_cpow, cpow_neg, inv_inv]
    rw [arg_ofReal_of_nonneg hx0.le]; exact Real.pi_ne_zero.symm
  have := integral_cpow_pole_kernel hσ h0 h (u := x⁻¹) (by positivity) (inv_le_one_of_one_le₀ hx)
  simp only [e, ← mul_assoc] at this ⊢
  rw [this]
  push_cast
  simp only [mul_inv, div_eq_mul_inv]
  ring

private lemma continuous_pole_line {σ : ℝ} (hσ : 1 < σ) {ρ : ℂ} (h : ρ.re ≤ 1) :
    Continuous fun t : ℝ => 1 / (σ + t * I - ρ) := by
  refine Continuous.div continuous_const (by fun_prop) fun t h0 => ?_
  have := norm_sub_ge (σ := σ) (t := t) h
  rw [h0, norm_zero] at this; linarith

private lemma norm_pole_line_le {σ : ℝ} (hσ : 1 < σ) {ρ : ℂ} (h : ρ.re ≤ 1) (t : ℝ) :
    ‖1 / (σ + t * I - ρ)‖ ≤ 1 / (σ - 1) := by
  rw [norm_div, norm_one]
  exact one_div_le_one_div_of_le (by linarith) (norm_sub_ge h)

variable {ι : Type*} {S : Finset ι} {r ρ : ι → ℂ} {b : ℕ → ℂ} {σ x : ℝ}

lemma continuous_sub_poles (hσ : 1 < σ) (hb : LSeriesSummable b σ) (hρ : ∀ j ∈ S, (ρ j).re ≤ 1) :
    Continuous fun t : ℝ => LSeries b (σ + t * I) - ∑ j ∈ S, r j / (σ + t * I - ρ j) := by
  refine (continuous_LSeries_line hb).sub (continuous_finsetSum _ fun j hj => ?_)
  simpa only [mul_one_div] using (continuous_pole_line hσ (hρ j hj)).const_mul (r j)

lemma norm_sub_poles_le (hσ : 1 < σ) (hb : LSeriesSummable b σ) (hρ : ∀ j ∈ S, (ρ j).re ≤ 1) (t : ℝ) :
    ‖LSeries b (σ + t * I) - ∑ j ∈ S, r j / (σ + t * I - ρ j)‖ ≤
      ∑' n, ‖LSeries.term b σ n‖ + (∑ j ∈ S, ‖r j‖) / (σ - 1) := by
  refine (norm_sub_le _ _).trans (add_le_add (norm_LSeries_line_le hb t) ((norm_sum_le _ _).trans ?_))
  rw [sum_div]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_one_div, norm_mul, ← mul_one_div ‖r j‖]
  gcongr; exact norm_pole_line_le hσ (hρ j hj) t

lemma integral_sub_poles (hσ : 1 < σ) (hb : LSeriesSummable b σ) (hρ : ∀ j ∈ S, 0 < (ρ j).re ∧ (ρ j).re ≤ 1)
    (hx : 1 ≤ x) :
    ∫ t : ℝ, (x : ℂ) ^ (σ + t * I : ℂ) * (LSeries b (σ + t * I) - ∑ j ∈ S, r j / (σ + t * I - ρ j)) *
        (1 / ((σ + t * I) * (σ + t * I + 1))) =
      2 * Real.pi * (∑ n ∈ Icc 1 ⌊x⌋₊, b n * (1 - n / x) -
        ∑ j ∈ S, r j * ((x : ℂ) ^ ρ j / (ρ j * (ρ j + 1)) - 1 / ρ j + 1 / ((ρ j + 1) * x))) := by
  have hx0 : 0 < x := by linarith
  have e : ∀ t : ℝ, (x : ℂ) ^ (σ + t * I : ℂ) * (LSeries b (σ + t * I) - ∑ j ∈ S, r j / (σ + t * I - ρ j)) *
        (1 / ((σ + t * I) * (σ + t * I + 1))) =
      (x : ℂ) ^ (σ + t * I : ℂ) * LSeries b (σ + t * I) * (1 / ((σ + t * I) * (σ + t * I + 1))) -
      ∑ j ∈ S, r j * ((x : ℂ) ^ (σ + t * I : ℂ) * (1 / (σ + t * I - ρ j)) *
        (1 / ((σ + t * I) * (σ + t * I + 1)))) := fun t => by
    rw [mul_sub, sub_mul, mul_sum, sum_mul]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  have hi : ∀ j ∈ S, Integrable fun t : ℝ => r j * ((x : ℂ) ^ (σ + t * I : ℂ) * (1 / (σ + t * I - ρ j)) *
        (1 / ((σ + t * I) * (σ + t * I + 1)))) := fun j hj =>
    (integrable_mul_kernel (by linarith) hx0 (continuous_pole_line hσ (hρ j hj).2)
      (norm_pole_line_le hσ (hρ j hj).2)).const_mul _
  simp only [e]
  rw [integral_sub (integrable_mul_kernel (by linarith) hx0 (continuous_LSeries_line hb) (norm_LSeries_line_le hb))
    (integrable_finsetSum _ hi), integral_finsetSum _ hi, integral_LSeries_kernel (by linarith) hb hx0,
    mul_sub, mul_sum S]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [integral_const_mul, integral_pole_kernel hσ (hρ j hj).1 (hρ j hj).2 hx]
  ring

end Science.Perron
