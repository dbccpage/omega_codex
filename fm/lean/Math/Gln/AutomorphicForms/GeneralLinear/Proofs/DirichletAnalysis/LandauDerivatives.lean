import Gln.AutomorphicForms.GeneralLinear.DirichletAnalysis.SeriesAndEntireFunctions

open Filter Complex Set Metric
open scoped Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.LandauLemma

def L {ι : Type} (Q : ι → ℝ) (p : ι) : ℝ := Real.log (Q p)

def F {ι : Type} (Q f : ι → ℝ) (n : ℕ) (p : ι) (s : ℂ) : ℂ :=
  (f p : ℂ) * (-(L Q p : ℂ)) ^ n * cexp (-(s * L Q p))

def D {ι : Type} (Q f : ι → ℝ) (n : ℕ) (s : ℂ) : ℂ := ∑' p, F Q f n p s

section
variable {ι : Type} {Q f : ι → ℝ}

lemma L_pos (hQ : ∀ p, 1 < Q p) (p : ι) : 0 < L Q p := Real.log_pos (hQ p)

lemma rpow_eq (hQ : ∀ p, 1 < Q p) (p : ι) (x : ℝ) :
    f p * Q p ^ (-x) = f p * Real.exp (-(x * L Q p)) := by
  rw [Real.rpow_def_of_pos (by linarith [hQ p]), L]; ring_nf

lemma term_eq (hQ : ∀ p, 1 < Q p) (p : ι) (x : ℝ) :
    ((f p * Q p ^ (-x) : ℝ) : ℂ) = F Q f 0 p (x : ℂ) := by
  rw [rpow_eq hQ, F]; push_cast; simp

lemma summable_mono (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) {b x : ℝ}
    (hb : Summable fun p => f p * Q p ^ (-b)) (hx : b ≤ x) :
    Summable fun p => f p * Q p ^ (-x) :=
  hb.of_nonneg_of_le (fun p => mul_nonneg (hf p) (Real.rpow_nonneg (by linarith [hQ p]) _))
    (fun p => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hQ p).le (by linarith)) (hf p))

lemma summable_bound (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) {a b : ℝ} (hab : b < a)
    (hb : Summable fun p => f p * Q p ^ (-b)) (n : ℕ) :
    Summable fun p => f p * L Q p ^ n * Real.exp (-(a * L Q p)) := by
  have hb' : Summable fun p => f p * Real.exp (-(b * L Q p)) := by
    simpa only [rpow_eq hQ] using hb
  refine (hb'.mul_right ((n ! : ℝ) / (a - b) ^ n)).of_nonneg_of_le
    (fun p => by have := (L_pos hQ p).le; have := hf p; positivity) (fun p => ?_)
  have hL := (L_pos hQ p).le
  have hd : 0 < a - b := by linarith
  have key : L Q p ^ n * Real.exp (-(a * L Q p)) ≤
      Real.exp (-(b * L Q p)) * ((n ! : ℝ) / (a - b) ^ n) := by
    have h1 := Real.pow_div_factorial_le_exp _ (mul_nonneg hd.le hL) n
    rw [mul_pow, div_le_iff₀ (by positivity)] at h1
    have e : Real.exp (-(a * L Q p)) * Real.exp ((a - b) * L Q p) = Real.exp (-(b * L Q p)) := by
      rw [← Real.exp_add]; ring_nf
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    calc L Q p ^ n * Real.exp (-(a * L Q p)) * (a - b) ^ n
        = Real.exp (-(a * L Q p)) * ((a - b) ^ n * L Q p ^ n) := by ring
      _ ≤ Real.exp (-(a * L Q p)) * (Real.exp ((a - b) * L Q p) * n !) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-(b * L Q p)) * n ! := by rw [← e]; ring
  calc f p * L Q p ^ n * Real.exp (-(a * L Q p))
      = f p * (L Q p ^ n * Real.exp (-(a * L Q p))) := by ring
    _ ≤ f p * (Real.exp (-(b * L Q p)) * ((n ! : ℝ) / (a - b) ^ n)) :=
        mul_le_mul_of_nonneg_left key (hf p)
    _ = _ := by ring

lemma norm_F (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) (n : ℕ) (p : ι) (s : ℂ) :
    ‖F Q f n p s‖ = f p * L Q p ^ n * Real.exp (-(s.re * L Q p)) := by
  have h1 := hf p
  have h2 := (L_pos hQ p).le
  simp [F, Complex.norm_exp, abs_of_nonneg h1, abs_of_nonneg h2]

lemma norm_F_le (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) (n : ℕ) (p : ι) {a : ℝ} (s : ℂ)
    (hs : a ≤ s.re) : ‖F Q f n p s‖ ≤ f p * L Q p ^ n * Real.exp (-(a * L Q p)) := by
  rw [norm_F hQ hf]
  have h2 := L_pos hQ p
  have h3 : 0 ≤ f p * L Q p ^ n := mul_nonneg (hf p) (pow_nonneg h2.le n)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) h3

lemma hasDerivAt_F (n : ℕ) (p : ι) (s : ℂ) : HasDerivAt (F Q f n p) (F Q f (n + 1) p s) s := by
  have h : HasDerivAt (fun w : ℂ => -(w * L Q p)) (-(1 * (L Q p : ℂ))) s :=
    ((hasDerivAt_id' s).mul_const _).neg
  have := (h.cexp).const_mul ((f p : ℂ) * (-(L Q p : ℂ)) ^ n)
  have e : F Q f (n + 1) p s =
      (f p : ℂ) * (-(L Q p : ℂ)) ^ n * (cexp (-(s * L Q p)) * -(1 * (L Q p : ℂ))) := by
    simp only [F, pow_succ]; ring
  rw [e]; exact this

lemma iter (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) {c : ℝ}
    (hc : ∀ x : ℝ, c < x → Summable fun p => f p * Q p ^ (-x)) :
    ∀ n : ℕ, ∀ s : ℂ, c < s.re → iteratedDeriv n (D Q f 0) s = D Q f n s := by
  intro n
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    obtain ⟨a, hca, has⟩ := exists_between hs
    obtain ⟨b, hcb, hba⟩ := exists_between hca
    have hU : IsOpen {w : ℂ | a < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hsU : s ∈ {w : ℂ | a < w.re} := has
    have heq : iteratedDeriv n (D Q f 0) =ᶠ[𝓝 s] D Q f n :=
      Filter.eventually_of_mem (hU.mem_nhds hsU) fun w hw => ih w (lt_trans hca hw)
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hd := Complex.hasSum_deriv_of_summable_norm (summable_bound hQ hf hba (hc b hcb) n)
      (fun p => fun w _ => (hasDerivAt_F (Q := Q) (f := f) n p w).differentiableAt.differentiableWithinAt)
      hU (fun p w hw => norm_F_le hQ hf n p w (le_of_lt hw)) hsU
    simp only [(hasDerivAt_F _ _ _).deriv] at hd
    exact hd.tsum_eq.symm

lemma diff (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) {c : ℝ}
    (hc : ∀ x : ℝ, c < x → Summable fun p => f p * Q p ^ (-x)) :
    DifferentiableOn ℂ (D Q f 0) {w : ℂ | c < w.re} := by
  intro s hs
  obtain ⟨a, hca, has⟩ := exists_between (show c < s.re from hs)
  obtain ⟨b, hcb, hba⟩ := exists_between hca
  have hU : IsOpen {w : ℂ | a < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have := Complex.differentiableOn_tsum_of_summable_norm (summable_bound hQ hf hba (hc b hcb) 0)
    (fun p => fun w _ => (hasDerivAt_F (Q := Q) (f := f) 0 p w).differentiableAt.differentiableWithinAt)
    hU (fun p w hw => norm_F_le hQ hf 0 p w (le_of_lt hw))
  exact (this.differentiableAt (hU.mem_nhds has)).differentiableWithinAt

end

end GeneralLinearForms.Proofs₂.LandauLemma
