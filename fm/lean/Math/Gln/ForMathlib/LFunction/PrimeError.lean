import Gln.ForMathlib.Analysis.Mellin.Laplace
import Gln.ForMathlib.Analysis.Mellin.PrimePowerWeight
import Gln.ForMathlib.LFunction.LogSeries
later_mathlib

open ArithmeticFunction Complex EulerProduct MeasureTheory Set Filter Mellin Topology

namespace LSeries

noncomputable abbrev roughPart {M : Type*} [Zero M] (Q : ℕ) (a : ℕ → M) : ℕ → M :=
  (Q + 1).smoothNumbersᶜ.indicator a

variable {a : ℕ → ℂ} {q : ℝ} {Q : ℕ}

theorem integral_tsum_mul_autocorrelation (hq : 1 < q) (zero : a 0 = 0) {z : ℂ}
    (hz : LSeriesSummable a z) :
    letI F (u : ℝ) := (∑' m : ℕ, a m * autocorrelation q (m / u.exp)) * exp (-(z * u))
    Integrable F ∧ ∫ u, F u = LSeries a z * autocorrelationTransform q z := by
  let W (u : ℝ) := autocorrelation q (Real.exp (-u)) * exp (-(z * u))
  have term_eq (u : ℝ) (m : ℕ) :
      a m * autocorrelation q (m / Real.exp u) * exp (-(z * u)) =
        term a z m * W (-Real.log m + u) := by
    obtain rfl | pos := m.eq_zero_or_pos
    · simp [zero]
    have ratio : Real.exp (-(-Real.log m + u)) = m / Real.exp u := by
      simp [neg_add_eq_sub, Real.exp_sub, Real.exp_log, pos]
    have power : exp (-(z * (-Real.log m + u : ℝ))) = m ^ z * exp (-(z * u)) := by
      rw [cpow_def_of_ne_zero (mod_cast pos.ne'), ← exp_add]
      push_cast
      ring_nf
    have power_ne : (m : ℂ) ^ z ≠ 0 := by simp [pos.ne']
    simp only [W, ratio, power, term_of_ne_zero pos.ne']
    field
  obtain ⟨integrable, integral_eq : ∫ u, W u = autocorrelationTransform q z⟩ :=
    integral_autocorrelation hq z
  simp only [← tsum_mul_right, term_eq, ← integral_eq]
  exact integrable.tsum_mul_comp_add hz fun m => -Real.log m

variable (ha : a =O[⊤] ⇑Λ)
include ha

theorem summable_indicator_smoothNumbers {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (Q.smoothNumbers.indicator a) s := by
  obtain ⟨C, pos, norm_le⟩ := ha.exists_pos
  have bounded (m) (mem : m ∈ Q.smoothNumbers) : ‖Λ m‖ ≤ Q := by
    rw [vonMangoldt_apply]
    split_ifs with power
    · have lt : m.minFac < Q :=
        Nat.mem_smoothNumbers'.1 mem _ (m.minFac_prime power.ne_one) m.minFac_dvd
      grw [← lt, Real.norm_of_nonneg (by positivity), Real.log_le_self (by positivity)]
    · simp
  have lt_one {p : ℕ} (hp : p.Prime) : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos hp.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast hp.one_lt) (neg_neg_of_pos hs)
  let χ : ℕ →* ℂ := (riemannZetaSummandHom (ne_zero_of_re_pos hs)).toMonoidHom
  have euler : Summable fun m : Q.smoothNumbers => ‖(m : ℂ) ^ (-s)‖ :=
    (summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (f := χ) lt_one Q).1
  have terms : term (Q.smoothNumbers.indicator a) s = Q.smoothNumbers.indicator (term a s) :=
    funext fun m => by by_cases mem : m ∈ Q.smoothNumbers <;> simp [term, mem]
  rw [LSeriesSummable, terms, ← summable_subtype_iff_indicator]
  refine (euler.mul_left (C * Q)).of_norm_bounded fun m => ?_
  calc ‖term a s m‖ = ‖a m‖ * ‖(m : ℂ) ^ (-s)‖ := by
        rw [term_of_ne_zero m.2.1, div_eq_mul_inv, ← cpow_neg, norm_mul]
    _ ≤ C * Q * ‖(m : ℂ) ^ (-s)‖ := by grw [eventually_top.1 norm_le.bound, bounded m m.2]

omit ha in
theorem autocorrelation_eq_zero (hq : 1 < q) (hQ : (2 * q) ^ 2 ≤ Q) {u : ℝ} (hu : u ≤ (2 * q).log)
    {m : ℕ} (rough : m ∉ (Q + 1).smoothNumbers) : autocorrelation q (m / u.exp) = 0 := by
  obtain rfl | pos := m.eq_zero_or_pos
  · simp [autocorrelation_zero]
  contrapose! rough
  have le := calc (m : ℝ)
    _ ≤ 2 * q * u.exp := (div_le_iff₀ u.exp_pos).1 (le_of_autocorrelation_ne_zero rough)
    _ ≤ Q := by grw [hu, Real.exp_log (by positivity), ← sq, hQ]
  exact Nat.mem_smoothNumbers_of_lt pos (Nat.lt_add_one_of_le (mod_cast le))

theorem hasLaplaceSingularPart_tsum_mul_autocorrelation (hq : 1 < q) (hQ : (2 * q) ^ 2 ≤ Q) :
    HasLaplaceSingularPart (fun u => ∑' m : ℕ, roughPart Q a m * autocorrelation q (m / u.exp))
      (autocorrelationTransform q * LSeries a) := by
  set b := roughPart Q a
  let c := (Q + 1).smoothNumbers.indicator a
  have b_eq : b = a - c := indicator_compl ..
  have small : abscissaOfAbsConv c ≤ (0 : ℝ) := abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    fun y => summable_indicator_smoothNumbers (s := y) ha
  have analytic :
      AnalyticOnNhd ℂ (-autocorrelationTransform q * LSeries c) {s | 0 < s.re} := fun s hs =>
    ((differentiable_autocorrelationTransform q).analyticAt s).neg.mul
      (LSeries_analyticOnNhd c s (small.trans_lt (mod_cast hs)))
  have zero : b 0 = 0 := by simp [b, eq_zero_of_isBigO_vonMangoldt ha not_isPrimePow_zero]
  have vanishes (u : ℝ) (hu : u ≤ 0) (m : ℕ) : b m * autocorrelation q (m / u.exp) = 0 := by
    by_cases smooth : m ∈ (Q + 1).smoothNumbers <;>
      simp [b, smooth, autocorrelation_eq_zero hq hQ (hu.trans (Real.log_nonneg (by linarith)))]
  refine ⟨_, analytic, fun z hz => ?_⟩
  have all : LSeriesSummable a z := LSeriesSummable_of_isBigO_vonMangoldt ha hz
  have few : LSeriesSummable c z := summable_indicator_smoothNumbers ha (one_pos.trans hz)
  obtain ⟨integrable, integral_eq⟩ := integral_tsum_mul_autocorrelation hq zero (b_eq ▸ all.sub few)
  refine ⟨integrable.integrableOn, ?_⟩
  calc _ = LSeries b z * autocorrelationTransform q z := by
        rw [laplace, setIntegral_eq_integral_of_forall_compl_eq_zero
          (by simp +contextual [vanishes]),
          integral_eq]
    _ = _ := by simp [b_eq, LSeries_sub all few, mul_comm (autocorrelationTransform q z), sub_mul, ← sub_eq_add_neg]

omit ha

noncomputable def primeError (a : ℕ → ℝ) (q u : ℝ) : ℝ :=
  (∑' m : ℕ,
    a m * autocorrelation q (m / u.exp) - 17 / 16 * (q - 1) * q.log * (u.exp + 1)) / (u / 2).exp

theorem exp_mul_primeError (a : ℕ → ℝ) (q s t : ℝ) :
    (s / 2).exp * (t / 2).exp * primeError a q (s - t) = t.exp * ∑' m : ℕ,
      a m * autocorrelation q (m / (s.exp / t.exp)) - 17 / 16 * (q - 1) * q.log *
      (s.exp + t.exp) := by
  have root : t.exp = (t / 2).exp * (t / 2).exp := by rw [← Real.exp_add, add_halves]
  rw [primeError, sub_div s, Real.exp_sub, Real.exp_sub, div_div_eq_mul_div, mul_div_assoc',
    div_eq_iff (Real.exp_ne_zero _)]
  generalize (∑' m : ℕ, _ : ℝ) = series
  rw [root]
  field

theorem primeError_nonpos (hq : 1 < q) (hQ : (2 * q) ^ 2 ≤ Q) (a : ℕ → ℝ) {u : ℝ}
    (hu : u ≤ (2 * q).log) : primeError (roughPart Q a) q u ≤ 0 := by
  have vanishes (m : ℕ) : roughPart Q a m * autocorrelation q (m / u.exp) = 0 := by
    by_cases smooth : m ∈ (Q + 1).smoothNumbers <;> simp [smooth, autocorrelation_eq_zero hq hQ hu]
  simp only [primeError, vanishes, tsum_zero, zero_sub, neg_div, neg_nonpos]
  positivity [sub_pos.2 hq, Real.log_pos hq]

end LSeries
