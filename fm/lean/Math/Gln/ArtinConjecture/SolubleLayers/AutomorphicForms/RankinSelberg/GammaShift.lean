import Mathlib
open Filter Topology Finset
open Complex hiding log exp
open Real (log)
namespace ArtinSoluble.X.A12.GammaRatio

theorem log_taylor {w : ℂ} {d m : ℝ} (m0 : 0 < m) (h : m ≤ w.re) (k : m ≤ w.re + d) :
    |log ‖w + d‖ - log ‖w‖ - d * (w.re / ‖w‖ ^ 2)| ≤ 2 * d ^ 2 * (m ^ 2)⁻¹ := by
  have l (x : ℝ) : log x = log (x ^ 2) / 2 := by simp
  have ea : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have eb : ‖w + d‖ ^ 2 = (w.re + d) ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; simp [sq]
  rw [l ‖w‖, l ‖w + d‖]
  generalize ‖w‖ ^ 2 = a at *; generalize ‖w + d‖ ^ 2 = b at *
  have la : m ^ 2 ≤ a := by nlinarith
  have lb : m ^ 2 ≤ b := by nlinarith
  have a0 := (pow_pos m0 2).trans_le la; have b0 := (pow_pos m0 2).trans_le lb
  have u := Real.log_le_sub_one_of_pos (div_pos b0 a0); have v := Real.log_le_sub_one_of_pos (div_pos a0 b0)
  rw [Real.log_div (by positivity) (by positivity)] at u v
  have e : b / a - 1 = 2 * (d * (w.re / a)) + d ^ 2 * a⁻¹ := by field_simp; rw [ea, eb]; ring
  have f : a / b + b / a - 2 + d ^ 2 * (d ^ 2 + 4 * w.im ^ 2) / (a * b) = 2 * (d ^ 2 * a⁻¹ + d ^ 2 * b⁻¹) := by field_simp; rw [ea, eb]; ring
  have : 0 ≤ d ^ 2 * (d ^ 2 + 4 * w.im ^ 2) / (a * b) := by positivity
  have : d ^ 2 * a⁻¹ ≤ d ^ 2 * (m ^ 2)⁻¹ := by gcongr
  have : d ^ 2 * b⁻¹ ≤ d ^ 2 * (m ^ 2)⁻¹ := by gcongr
  have : 0 ≤ d ^ 2 * a⁻¹ := by positivity
  rw [abs_le]; constructor <;> linarith

theorem tendsto_log {z : ℂ} (h : 0 < z.re) :
    Tendsto (fun n : ℕ => z.re * log n + log n.factorial - ∑ j ∈ range (n + 1), log ‖z + j‖) atTop (𝓝 (log ‖Gamma z‖)) := by
  refine ((GammaSeq_tendsto_Gamma z).norm.log (norm_ne_zero_iff.2 (Gamma_ne_zero_of_re_pos h))).congr' ((eventually_gt_atTop 0).mono fun n n0 => ?_)
  have k (j : ℕ) (_ : j ∈ range (n + 1)) : ‖z + j‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_re_pos (by simp; positivity))
  simp only [GammaSeq, norm_div, norm_mul, norm_prod, norm_natCast_cpow_of_pos n0, Complex.norm_natCast]
  rw [Real.log_div (by positivity) (prod_ne_zero_iff.2 k), Real.log_prod k, Real.log_mul, Real.log_rpow] <;> positivity

theorem log_gamma (A : ℝ) {m : ℝ} (m0 : 0 < m) : ∃ K, ∀ (z : ℂ) (d : ℝ), |d| ≤ A → m ≤ z.re → m ≤ z.re + d →
    |log ‖Gamma (z + d)‖ - log ‖Gamma z‖ - d * log ‖z‖| ≤ K := by
  have s : Summable fun j : ℕ => ((j + m) ^ 2)⁻¹ := by simpa using (Real.summable_one_div_nat_add_rpow m 2).2 one_lt_two
  obtain ⟨K, s⟩ := s.mul_left (2 * A + 2 * A ^ 2)
  refine ⟨K, fun z d le h k => ?_⟩
  have A0 := (abs_nonneg _).trans le
  have t := (((tendsto_log (z := z + d) (m0.trans_le k)).sub (tendsto_log (m0.trans_le h))).sub
    ((((tendsto_natCast_div_add_atTop (1 + z)).norm.log (by simp)).add_const (log ‖z‖)).const_mul d)).abs
  rw [norm_one, Real.log_one, zero_add] at t
  refine le_of_tendsto t ((eventually_gt_atTop 0).mono fun n n0 => le_trans ?_ (sum_le_hasSum (range (n + 1)) (fun _ _ => by positivity) s))
  refine le_of_eq_of_le (congrArg _ ?_) ((abs_sum_le_sum_abs
    (fun j : ℕ => d * (log ‖z + (j + 1 : ℕ)‖ - log ‖z + j‖) - (log ‖z + d + j‖ - log ‖z + j‖)) _).trans (sum_le_sum fun j _ => ?_))
  · have := m0.trans_le h
    rw [sum_sub_distrib, ← mul_sum, sum_range_sub fun j : ℕ => log ‖z + j‖, sum_sub_distrib, norm_div, Complex.norm_natCast,
      Real.log_div (by positivity) (norm_ne_zero_iff.2 (ne_zero_of_re_pos (by simp; positivity))), add_re, ofReal_re,
      show z + (n + 1 : ℕ) = n + (1 + z) by push_cast; ring]
    ring
  have p : 0 < j + m := by positivity
  have a := log_taylor (w := z + j) (d := d) p (by simp; linarith) (by simp; linarith)
  have b := log_taylor (w := z + j) (d := 1) p (by simp; linarith) (by simp; linarith)
  rw [← sq_abs d] at a; grw [le] at a
  have := (abs_sub _ _).trans (add_le_add ((abs_mul _ _).trans_le (mul_le_mul le b (abs_nonneg _) A0)) a)
  refine le_of_eq_of_le (congrArg _ ?_) (this.trans_eq (by ring))
  push_cast; rw [add_right_comm z d, ← add_assoc]; ring

theorem stirling_norm_gamma_add_bounds (A : ℝ) (A0 : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (d : ℝ), |d| ≤ A → A⁻¹ ≤ z.re → A⁻¹ ≤ z.re + d →
    C⁻¹ * (1 + ‖z‖) ^ d * ‖Gamma z‖ ≤ ‖Gamma (z + d)‖ ∧ ‖Gamma (z + d)‖ ≤ C * (1 + ‖z‖) ^ d * ‖Gamma z‖ := by
  have m0 := inv_pos.2 A0
  obtain ⟨K, hK⟩ := log_gamma A m0
  refine ⟨_, Real.exp_pos (K + A * A), fun z d le h k => ?_⟩
  have n := h.trans (re_le_norm z); have z0 := m0.trans_le n
  have : |log (1 + ‖z‖) - log ‖z‖| ≤ A := by
    rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log z0 (by simp))), ← Real.log_div (by positivity) z0.ne']
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq_of_le (by field_simp; ring) (inv_le_of_inv_le₀ A0 n))
  have ⟨_, _⟩ := abs_le.1 ((abs_mul _ _).trans_le (mul_le_mul le this (abs_nonneg _) A0.le))
  have ⟨_, _⟩ := abs_le.1 (hK z d le h k)
  have e {z : ℂ} (h : A⁻¹ ≤ z.re) := Real.exp_log (norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (m0.trans_le h)))
  rw [← e h, ← e (z := z + d) k, Real.rpow_def_of_pos (by positivity)]
  simp only [← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
  constructor <;> linarith

theorem inv_gamma_le {w : ℂ} {B : ℝ} (N : ℕ) (h : ‖w‖ + N ≤ B) : ‖Gamma w‖⁻¹ ≤ B ^ N * ‖Gamma (w + N)‖⁻¹ := by
  have B0 : 0 ≤ B := le_trans (by positivity) h
  induction N with
  | zero => simp
  | succ N ih =>
    replace h : ‖w‖ + N ≤ B := le_trans (by simp) h
    refine (ih h).trans ?_
    rw [← norm_inv, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one, norm_mul, norm_inv, pow_succ, mul_assoc, Nat.cast_succ, add_assoc]
    gcongr; exact (norm_add_le _ _).trans (by simpa)

theorem ratio {N : ℕ} (N1 : (1 : ℝ) ≤ N) : ∃ C ≥ 1, ∀ (t : ℂ) (k B : ℝ), 1 - N ≤ t.re → t.re ≤ 0 → 0 ≤ k → 1 + ‖t‖ + k + N ≤ B →
    ‖(Gammaℂ (t + k))⁻¹ / (Gammaℂ (1 - t + k))⁻¹‖ ≤ C * B ^ (2 * N) := by
  obtain ⟨C, C0, st⟩ := stirling_norm_gamma_add_bounds N (by positivity)
  refine ⟨max C 1, le_max_right .., fun t k B lo hi k0 le => ?_⟩
  have i := inv_le_one_of_one_le₀ N1
  have n := norm_add_le t k; rw [Complex.norm_of_nonneg k0] at n
  have B0 : 0 ≤ B := le_trans (by positivity) le
  have a := (st (t + k + N) (1 - 2 * t.re - N) (abs_le.2 ⟨by linarith, by linarith⟩) (by simp; linarith) (by simp; linarith)).2
  rw [show t + k + N + (1 - 2 * t.re - N : ℝ) = starRingEnd ℂ (1 - t + k) by apply Complex.ext <;> simp; ring, Gamma_conj, norm_conj] at a
  have b : (1 + ‖t + k + N‖) ^ (1 - 2 * t.re - N) ≤ B ^ N := (Real.rpow_le_rpow_of_exponent_le (z := N) (by simp) (by linarith)).trans (by
    rw [Real.rpow_natCast]; gcongr; linarith [norm_add_le (t + k) N, Complex.norm_natCast N])
  have g := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (s := t + k + N) (by simp; linarith))
  have e (s : ℂ) : ‖Gammaℂ s‖ = 2 * (2 * Real.pi) ^ (-s).re * ‖Gamma s‖ := by rw [← norm_cpow_eq_rpow_re_of_pos Real.two_pi_pos]; simp [Gammaℂ]
  have p : (2 * Real.pi) ^ (-(1 - t + k)).re ≤ (2 * Real.pi) ^ (-(t + k)).re :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by simp; linarith)
  have q := inv_gamma_le (w := t + k) (B := B) N (by linarith)
  rw [div_inv_eq_mul, norm_mul, norm_inv, e, e, mul_inv]
  grw [p, q, a, b, ← le_max_left C 1]
  apply le_of_eq; field_simp; ring

end ArtinSoluble.X.A12.GammaRatio
