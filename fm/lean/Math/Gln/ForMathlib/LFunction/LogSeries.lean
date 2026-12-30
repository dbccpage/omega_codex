import Gln.ForMathlib.Compatibility02.Lemmas
import Gln.ForMathlib.Compatibility.ShortNames
later_mathlib

open ArithmeticFunction Asymptotics Complex Filter

namespace LSeries

variable {a : ℕ → ℂ} {s : ℂ}

theorem eq_zero_of_isBigO_vonMangoldt (ha : a =O[⊤] ⇑Λ) {n : ℕ} (hn : ¬ IsPrimePow n) : a n = 0 :=
  eventually_top.1 ha.eq_zero_imp n (vonMangoldt_eq_zero_iff.2 hn)

theorem _root_.LSeriesSummable_of_isBigO_vonMangoldt (ha : a =O[⊤] ⇑Λ) (hs : 1 < s.re) :
    LSeriesSummable a s := by
  obtain ⟨C, norm_le⟩ := isBigO_top.1 ha
  refine ((LSeriesSummable_vonMangoldt hs).smul (C : ℂ)).norm.of_norm_bounded
    fun n => norm_term_le s ?_
  simpa [abs_mul] using (norm_le n).trans (le_abs_self _)

theorem _root_.LSeriesSummable.div_log (ha : LSeriesSummable a s) :
    LSeriesSummable (fun n => a n / Real.log n) s := by
  refine ha.norm.of_norm_bounded_eventually_nat ?_
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n one_le_log
  refine norm_term_le s ?_
  rw [norm_div, norm_real]
  exact div_le_self (norm_nonneg _) (one_le_log.trans (Real.le_norm_self _))

variable (a s) in
noncomputable def ofLogDeriv : ℂ := exp (LSeries (fun n => a n / Real.log n) s)

@[simp] theorem ofLogDeriv_ne_zero : ofLogDeriv a s ≠ 0 := exp_ne_zero _

theorem ofLogDeriv_add {b : ℕ → ℂ} (ha : a =O[⊤] ⇑Λ) (hb : b =O[⊤] ⇑Λ) (hs : 1 < s.re) :
    ofLogDeriv (a + b) s = ofLogDeriv a s * ofLogDeriv b s := by
  simp only [ofLogDeriv, ← exp_add, Pi.add_apply, add_div]
  exact congrArg exp <| LSeries_add (LSeriesSummable_of_isBigO_vonMangoldt ha hs).div_log
    (LSeriesSummable_of_isBigO_vonMangoldt hb hs).div_log

theorem ofLogDeriv_sum {ι : Type*} (I : Finset ι) {b : ι → ℕ → ℂ} (hb : ∀ i, b i =O[⊤] ⇑Λ)
    (hs : 1 < s.re) : ofLogDeriv (∑ i ∈ I, b i) s = ∏ i ∈ I, ofLogDeriv (b i) s := by
  simp only [ofLogDeriv, ← exp_sum, Finset.sum_apply, Finset.sum_div]
  rw [← LSeries_sum fun i _ => (LSeriesSummable_of_isBigO_vonMangoldt (hb i) hs).div_log,
    Finset.sum_fn]

theorem exists_norm_ofLogDeriv_le (ha : a =O[⊤] ⇑Λ) (zero : ∀ᶠ p in atTop, p.Prime → a p = 0) :
    ∃ C, ∀ s : ℂ, 1 < s.re → ‖ofLogDeriv a s‖ ≤ C := by
  obtain ⟨C, norm_le⟩ := isBigO_top.1 ha
  have summable : LSeriesSummable a 1 := by
    refine ((vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).mul_left
      C).of_norm_bounded_eventually_nat (zero.mono fun n hn => ?_)
    by_cases prime : n.Prime
    · simp [prime, term, hn prime]
    · grw [term_of_ne_zero' one_ne_zero, norm_div, norm_le]
      simp [prime, vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0,
        mul_div_assoc, abs_of_nonneg]
  let ℓ (n : ℕ) := a n / Real.log n
  refine ⟨Real.exp (∑' n, ‖term ℓ 1 n‖), fun s hs => ?_⟩
  have le : ‖LSeries ℓ s‖ ≤ ∑' n, ‖term ℓ 1 n‖ :=
    tsum_of_norm_bounded summable.div_log.norm.hasSum (norm_term_le_of_re_le_re ℓ hs.le)
  grw [ofLogDeriv, norm_exp_le_exp_norm, le]

theorem poleOrder_le_of_eq_at_primes {b : ℕ → ℂ} (ha : a =O[⊤] ⇑Λ) (hb : b =O[⊤] ⇑Λ)
    (same : ∀ᶠ p in atTop, p.Prime → a p = b p) {f g : ℂ → ℂ} {k l : ℕ}
    (f_eq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) ^ k * ofLogDeriv a s)
    (g_eq : ∀ s : ℂ, 1 < s.re → g s = (s - 1) ^ l * ofLogDeriv b s) (ne : f 1 ≠ 0)
    (hf : Differentiable ℂ f := by fun_prop) (hg : Differentiable ℂ g := by fun_prop) : k ≤ l := by
  by_contra! lt
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have small : (a - b) =O[⊤] ⇑Λ := ha.sub hb
  obtain ⟨C, le⟩ := exists_norm_ofLogDeriv_le small (same.mono (by simp +contextual))
  have bound (s : ℂ) (hs : 1 < s.re) := calc ‖f s‖
    _ = ‖(s - 1) ^ (e + 1) * g s * ofLogDeriv (a - b) s‖ := by
      rw [f_eq s hs, g_eq s hs, mul_assoc, mul_assoc, ← ofLogDeriv_add hb small hs, add_sub_cancel]
      ring_nf
    _ ≤ ‖s - 1‖ ^ (e + 1) * ‖g s‖ * C := by grw [norm_mul, norm_mul, norm_pow, le s hs]
  have := hg.continuous
  simpa [ne] using
    le_on_closure (s := {s : ℂ | 1 < s.re}) bound hf.continuous.norm.continuousOn
      (Continuous.continuousOn (by fun_prop)) (x := 1) (by simp)

theorem one_le_norm_ofLogDeriv_mul {a : ℕ → ℝ} (ha : (fun n => (a n : ℂ)) =O[⊤] ⇑Λ)
    (nonneg : ∀ n, 0 ≤ a n) {x : ℝ} (hx : 1 < x) {w : ℂ} (hw : w.re = 0) :
    letI L := ofLogDeriv (a ·)
    1 ≤ ‖L x ^ 3 * L (x + w) ^ 4 * L (x + 2 * w)‖ := by
  let b (n : ℕ) : ℂ := a n / Real.log n
  have sum {s : ℂ} (hs : s.re = x) : HasSum (term b s) (LSeries b s) :=
    (LSeriesSummable_of_isBigO_vonMangoldt ha (hx.trans_eq hs.symm)).div_log.hasSum
  have term_nonneg (n) : 0 ≤ (3 * term b x n + 4 * term b (x + w) n + term b (x + 2 * w) n).re := by
    obtain rfl | ne := eq_or_ne n 0
    · simp
    let c : ℝ := a n / Real.log n / n ^ x
    let u : ℂ := n ^ (-w)
    have unit : u.re * u.re + u.im * u.im = 1 := by
      simp [u, ← normSq_apply, normSq_eq_norm_sq, norm_natCast_cpow_of_pos ne.bot_lt, hw]
    have factor : 3 * term b x n + 4 * term b (x + w) n + term b (x + 2 * w) n =
        c * (3 + 4 * u + u * u) := by
      simp only [term_of_ne_zero ne, c, u, two_mul, cpow_add _ _ (Nat.cast_ne_zero.2 ne), cpow_neg]
      push_cast [b, ofReal_cpow n.cast_nonneg]
      ring
    have square : (3 + 4 * u + u * u).re = 2 * (1 + u.re) ^ 2 := by
      simp
      linarith
    rw [factor, re_ofReal_mul, square]
    positivity [nonneg n]
  have total : 0 ≤ (3 * LSeries b x + 4 * LSeries b (x + w) + LSeries b (x + 2 * w)).re :=
    HasSum.nonneg term_nonneg <| hasSum_re <| (((sum rfl).mul_left 3).add
      ((sum (by simp [hw])).mul_left 4)).add (sum (by simp [hw]))
  simpa only [ofLogDeriv, ← exp_nat_mul, ← exp_add, norm_exp, Real.one_le_exp_iff] using! total

theorem hasDerivAt_ofLogDeriv (ha : a =O[⊤] ⇑Λ) (hs : 1 < s.re) :
    HasDerivAt (ofLogDeriv a) (ofLogDeriv a s * -LSeries a s) s := by
  have logMul_eq {n : ℕ} (hn : n ≠ 0) : logMul (fun n => a n / Real.log n) n = a n := by
    rcases eq_or_ne n 1 with rfl | ne_one
    · simp [eq_zero_of_isBigO_vonMangoldt ha not_isPrimePow_one]
    · have log_pos : 0 < Real.log n := Real.log_pos (mod_cast by omega)
      rw [logMul, ← natCast_log, mul_div_cancel₀ _ (ofReal_ne_zero.2 log_pos.ne')]
  have abscissa_le : abscissaOfAbsConv (fun n => a n / Real.log n) ≤ (1 : ℝ) :=
    abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      (LSeriesSummable_of_isBigO_vonMangoldt ha hy).div_log
  rw [← LSeries_congr logMul_eq]
  exact (LSeries_hasDerivAt (abscissa_le.trans_lt (mod_cast hs))).cexp

theorem logDeriv_eq_of_eq_zpow_mul_ofLogDeriv {f : ℂ → ℂ} {m : ℤ} (ha : a =O[⊤] ⇑Λ)
    (eq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) ^ m * ofLogDeriv a s) (hs : 1 < s.re) :
    logDeriv f s = m / (s - 1) - LSeries a s := by
  have ne : s - 1 ≠ 0 := ne_zero_of_re_pos (by simpa)
  have derivative := hasDerivAt_ofLogDeriv ha hs
  have near : f =ᶠ[nhds s] fun s => (s - 1) ^ m * ofLogDeriv a s :=
    (continuous_re.continuousAt.eventually_const_lt hs).mono eq
  rw [(logDeriv_congr_nhds near).eq_of_nhds,
    CompatibilityTheory.logDeriv_mul (f := fun s => (s - 1) ^ m) s (zpow_ne_zero m ne) (by simp)
      (by fun_prop (disch := exact .inl ne)) derivative.differentiableAt,
    logDeriv_fun_zpow (by fun_prop), logDeriv_apply, logDeriv_apply, derivative.deriv,
    mul_div_cancel_left₀ _ ofLogDeriv_ne_zero]
  simp [div_eq_mul_inv, sub_eq_add_neg]

end LSeries
