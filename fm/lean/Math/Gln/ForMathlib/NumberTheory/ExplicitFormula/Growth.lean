import Gln.ForMathlib.NumberTheory.ExplicitFormula.Proof.Defs
import Gln.ForMathlib.NumberTheory.LargeSieve.Quadratic.Mellin

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace Science.ExplicitFormula

lemma SmallRight.mul {f g : ℂ → ℂ} (hf : SmallRight f) (hg : SmallRight g) :
    SmallRight fun s => f s * g s := by
  obtain ⟨C, hC, h⟩ := hf
  obtain ⟨D, hD, h'⟩ := hg
  refine ⟨C + D, by positivity, fun s hs => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  gcongr
  exacts [h s hs, h' s hs]

lemma SmallRight.congr {f g : ℂ → ℂ} (hf : SmallRight f) (h : ∀ s : ℂ, 1 / 2 ≤ s.re → g s = f s) :
    SmallRight g := by
  obtain ⟨C, hC, h'⟩ := hf
  exact ⟨C, hC, fun s hs => h s hs ▸ h' s hs⟩

private lemma smallRight_of_exp {f : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖f s‖ ≤ Real.exp (C * (1 + ‖s‖))) : SmallRight f := by
  refine ⟨C, hC, fun s hs => (h s hs).trans ?_⟩
  gcongr
  exact Real.self_le_rpow_of_one_le (by linarith [norm_nonneg s]) (by norm_num)

lemma smallRight_of_poly {f : ℂ → ℂ} {D : ℝ} {k : ℕ}
    (h : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖f s‖ ≤ D * (‖s‖ + 1) ^ k) : SmallRight f := by
  refine smallRight_of_exp (C := |D| + k) (by positivity) fun s hs => (h s hs).trans ?_
  rw [add_mul, Real.exp_add, Real.exp_nat_mul]
  have h1 : D ≤ Real.exp (|D| * (1 + ‖s‖)) := by
    have := Real.add_one_le_exp (|D| * (1 + ‖s‖))
    nlinarith [le_abs_self D, mul_nonneg (abs_nonneg D) (norm_nonneg s)]
  have h2 : ‖s‖ + 1 ≤ Real.exp (1 + ‖s‖) := by linarith [Real.add_one_le_exp (1 + ‖s‖)]
  gcongr

private lemma real_Gamma_le {x y : ℝ} (hx : 1 / 4 ≤ x) (hy : x + 2 ≤ y) :
    Real.Gamma x ≤ 4 * Real.exp (4 * y ^ (5 / 4 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hG := Real.Gamma_pos_of_pos hx0
  have e : Real.Gamma (x + 2) = (x + 1) * (x * Real.Gamma x) := by
    rw [show x + 2 = x + 1 + 1 by ring, Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one hx0.ne']
  set n := ⌈x⌉₊ + 1 with hn
  have hn1 : x + 1 ≤ n := by rw [hn]; push_cast; linarith [Nat.le_ceil x]
  have hn2 : (n : ℝ) ≤ y := by rw [hn]; push_cast; linarith [Nat.ceil_lt_add_one hx0.le]
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : Real.Gamma (x + 2) ≤ Real.Gamma (n + 1) :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (by simp; linarith) (by simp; linarith) (by linarith)
  have h2 : Real.Gamma (n + 1) ≤ Real.exp (4 * y ^ (5 / 4 : ℝ)) := by
    rw [Real.Gamma_nat_eq_factorial]
    calc (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast n.factorial_le_pow
      _ = Real.exp (n * Real.log n) := by rw [Real.exp_nat_mul, Real.exp_log hn0]
      _ ≤ Real.exp (n * ((n : ℝ) ^ (1 / 4 : ℝ) / (1 / 4))) := by
          gcongr; exact Real.log_le_rpow_div hn0.le (by norm_num)
      _ = Real.exp (4 * (n : ℝ) ^ (5 / 4 : ℝ)) := by
          rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add_one hn0.ne']; ring_nf
      _ ≤ _ := by gcongr
  nlinarith [mul_nonneg (mul_nonneg hx0.le hx0.le) hG.le, mul_nonneg (sub_nonneg.mpr hx) hG.le]

lemma smallRight_Gammaℝ {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) : SmallRight fun s => Gammaℝ (s + κ) := by
  refine ⟨3 + 4 * 3 ^ (5 / 4 : ℝ), by positivity, fun s hs => ?_⟩
  have hre : ((s + κ) / 2 : ℂ).re = (s.re + κ) / 2 := by simp
  have hs' := re_le_norm s
  have a1 : ‖(π : ℂ) ^ (-(s + κ) / 2)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) ?_
    simp
    linarith
  have a2 := (LargeSieve.Quadratic.norm_Gamma_le (z := (s + κ) / 2) (by rw [hre]; linarith)).trans
    (real_Gamma_le (y := 3 * (1 + ‖s‖)) (by rw [hre]; linarith)
      (by rw [hre]; linarith [norm_nonneg s]))
  have a3 : (1 : ℝ) ≤ (1 + ‖s‖) ^ (5 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [norm_nonneg s]) (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc] at a2
  beta_reduce
  rw [Gammaℝ_def, norm_mul, add_mul, Real.exp_add]
  refine (mul_le_of_le_one_left (norm_nonneg _) a1).trans (a2.trans ?_)
  gcongr
  linarith [Real.add_one_le_exp (3 * (1 + ‖s‖) ^ (5 / 4 : ℝ))]

lemma growth_of_functional_equation {E E' : ℂ → ℂ} (hE : SmallRight E) (hE' : SmallRight E')
    {Q : ℝ} (hQ : 0 < Q) {ε : ℂ} (hfe : ∀ s, E (1 - s) = (Q : ℂ) ^ (s - 1 / 2) * ε * E' s) :
    ∃ C : ℝ, ∀ z, ‖E z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (5 / 4 : ℝ)) := by
  have hq : SmallRight fun s => (Q : ℂ) ^ (s - 1 / 2) := by
    refine smallRight_of_exp (C := |Real.log Q|) (abs_nonneg _) fun s hs => ?_
    rw [norm_cpow_eq_rpow_re_of_pos hQ, Real.rpow_def_of_pos hQ, Real.exp_le_exp]
    have : (s - 1 / 2).re = s.re - 1 / 2 := by simp
    rw [this]
    refine (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)).trans ?_
    gcongr
    linarith [re_le_norm s]
  have hε : SmallRight fun _ => ε := smallRight_of_poly (D := ‖ε‖) (k := 0) (by simp)
  obtain ⟨C, hC, h⟩ := hE
  obtain ⟨D, hD, h'⟩ := (hq.mul hε).mul hE'
  refine ⟨C + D * 2 ^ (5 / 4 : ℝ), fun z => ?_⟩
  rcases le_total (1 / 2) z.re with hz | hz
  · refine (h z hz).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have := h' (1 - z) (by simp only [sub_re, one_re]; linarith)
    beta_reduce at this
    rw [← hfe, sub_sub_cancel] at this
    refine this.trans (Real.exp_le_exp.mpr ?_)
    have b : ‖1 - z‖ ≤ 1 + ‖z‖ := by simpa using norm_sub_le 1 z
    calc _ ≤ D * (2 * (1 + ‖z‖)) ^ (5 / 4 : ℝ) := by gcongr; linarith [norm_nonneg z]
      _ = D * 2 ^ (5 / 4 : ℝ) * (1 + ‖z‖) ^ (5 / 4 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hC

lemma hasDerivAt_Gammaℝ {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt Gammaℝ (Gammaℝ z * ((digamma (z / 2) - Real.log π) / 2)) z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz2 : 0 < (z / 2).re := by simpa using hz
  have hG := Gamma_ne_zero_of_re_pos hz2
  have hd : DifferentiableAt ℂ Gamma (z / 2) := by
    refine differentiableAt_Gamma _ fun m hm => ?_
    rw [hm] at hz2
    simp at hz2
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have d1 := (((hasDerivAt_id z).neg.div_const 2).const_cpow (c := (π : ℂ)) (Or.inl hπ))
  have d2 := hd.hasDerivAt.comp z ((hasDerivAt_id z).div_const 2)
  refine (d1.mul d2).congr_deriv ?_
  simp only [Gammaℝ_def, digamma_def, logDeriv_apply, ofReal_log Real.pi_pos.le, Pi.neg_apply,
    id, Function.comp]
  field_simp
  ring

end Science.ExplicitFormula
