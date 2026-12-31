import Gln.ForMathlib.LFunction.PrimeError
import Gln.ForMathlib.LFunction.WeilForm
later_mathlib

open Function Set Filter MeasureTheory Mellin Real Topology

namespace ExplicitFormula

variable {G : Type*} {N : ℕ} {q : ℝ}

structure Ladder (G : Type*) (N : ℕ) (q : ℝ) where
  sheet : Fin N → G
  step : ℝ
  le_step : log (2 * q) ≤ step

namespace Ladder

variable (T : Ladder G N q)

noncomputable def scale (i : Fin N) : ℝ := exp (i * T.step)

noncomputable def rate (i : Fin N) : ℝ := (i + 1) * T.step + log N

theorem scale_pos (i : Fin N) : 0 < T.scale i := exp_pos _

theorem mul_scale_le {i : Fin N} {j : ℕ} (hq : 1 ≤ q) (lt : i < j) :
    2 * q * T.scale i ≤ exp (j * T.step) := by
  have step_nonneg : 0 ≤ T.step := (log_nonneg (by linarith)).trans T.le_step
  grw [scale, le_exp_log (2 * q), T.le_step, ← exp_add, ← one_add_mul,
    show (1 + i : ℝ) ≤ j from mod_cast by omega]

variable (hq : 1 ≤ q)
include hq

theorem log_two_le_step : log 2 ≤ T.step := (log_le_log two_pos (by linarith)).trans T.le_step

theorem step_pos : 0 < T.step := (log_pos one_lt_two).trans_le (T.log_two_le_step hq)

theorem one_le_scale (i : Fin N) : 1 ≤ T.scale i := one_le_exp (by positivity [T.step_pos hq])

theorem one_le_two_mul_rate (i : Fin N) : 1 ≤ 2 * T.rate i := by
  grw [rate, ← T.log_two_le_step hq, ← log_natCast_nonneg, ← i.1.cast_nonneg, ← log_two_gt_d9]
  norm_num

theorem sum_mul_log_div_le {h : Fin N → ℝ} (pos : ∀ i, 0 < h i) :
    ∑ i, T.scale i * h i ^ 2 * log ((∑ j, h j) / h i) ≤
      3 * ∑ i, T.scale i * h i ^ 2 * T.rate i := by
  set M := ∑ j, h j
  let size (i) := T.scale i * h i ^ 2
  have each (i) : size i * log (M / h i) ≤ size i * T.rate i + h i * M / N := by
    have M_pos : 0 < M := Finset.sum_pos (fun j _ => pos j) ⟨i, Finset.mem_univ i⟩
    have N_pos : (0 : ℝ) < N := mod_cast i.pos
    have ⟨s_pos, h_pos⟩ := And.intro (T.scale_pos i) (pos i)
    let t := M / (T.scale i * N * h i)
    have log_le : log (T.scale i * N) ≤ T.rate i := by
      rw [log_mul s_pos.ne' N_pos.ne', scale, log_exp, rate]
      linarith [T.step_pos hq]
    calc _ = size i * log (T.scale i * N * t) := by
          rw [show T.scale i * N * t = M / h i by field [t]]
      _ ≤ size i * (T.rate i + t) := by
          grw [log_mul (by positivity) (by positivity), log_le, log_le_self (by positivity)]
      _ = _ := by field [size, t]
  have square := calc M ^ 2 / N
    _ ≤ ∑ i, h i ^ 2 := div_le_of_le_mul₀ N.cast_nonneg (by positivity)
        (by simpa [mul_comm] using sq_sum_le_card_mul_sum_sq (s := .univ) (f := h))
    _ ≤ ∑ i, 2 * (size i * T.rate i) := Finset.sum_le_sum fun i _ => by
        linear_combination h i ^ 2 *
          one_le_mul_of_one_le_of_one_le (T.one_le_scale hq i) (T.one_le_two_mul_rate hq i)
  grw [each, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← sq, square,
    ← Finset.mul_sum]
  linarith

omit hq

variable [DecidableEq G] (h h' : Fin N → ℝ)

noncomputable def trapezoidSum (τ : G) (μ : ℝ) : ℝ :=
  ∑ i with T.sheet i = τ, h i * trapezoid q (μ / T.scale i)

variable [Fintype G]

theorem degreeProduct_trapezoidSum (hq : 1 < q) : degreeProduct (T.trapezoidSum h) =
    17 / 16 * (q - 1) * log q * (∑ i, h i * T.scale i) * ∑ j, h j := by
  let φ (i) (μ : ℝ) := trapezoid q (μ / T.scale i)
  have length (i) : IntegrableOn (φ i) (Ioi 0) ∧
      ∫ μ in Ioi 0, φ i μ = T.scale i * (17 / 16 * (q - 1)) := by
    simpa [trapezoidTransform_one hq] using integral_trapezoid_div_mul_zpow hq (T.scale_pos i) 1
  have mass (i) : IntegrableOn (fun μ => φ i μ / μ) (Ioi 0) ∧ ∫ μ in Ioi 0, φ i μ / μ = log q := by
    simpa [trapezoidTransform_zero hq] using! integral_trapezoid_div_mul_zpow hq (T.scale_pos i) 0
  calc _ = (∑ i, h i * ∫ μ in Ioi 0, φ i μ) * ∑ j, h j * ∫ μ in Ioi 0, φ j μ / μ := by
        simp only [degreeProduct, trapezoidSum, Finset.sum_div, mul_div_assoc, φ,
          integral_finsetSum _ fun i _ => (length i).1.const_mul _, integral_const_mul,
          integral_finsetSum _ fun i _ => (mass i).1.const_mul _, Finset.sum_fiberwise]
    _ = _ := by
        simp only [(length _).2, (mass _).2, ← mul_assoc, ← Finset.sum_mul]
        ring

variable [Group G] (Λ : G → ℕ → ℝ)

theorem primeSide_trapezoidSum (hq : 1 < q) :
    primeSide Λ (T.trapezoidSum h) = ∑ i, ∑ j, h i * h j * T.scale j * ∑' m : ℕ,
      Λ (T.sheet j * (T.sheet i)⁻¹) m * autocorrelation q (m / (T.scale i / T.scale j)) := by
  let φ (i) (μ : ℝ) := trapezoid q (μ / T.scale i)
  let w (i j) (m : ℕ) := autocorrelation q (m / (T.scale i / T.scale j))
  have pos := T.scale_pos
  have integrable (i j) (m : ℝ) : IntegrableOn (fun μ => φ i (m * μ) * φ j μ) (Ioi 0) :=
    .bdd_mul (by simpa using! (integral_trapezoid_div_mul_zpow hq (pos j) 1).1)
      (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => abs_trapezoid_le_one ..)
  have pair (i j) (m : ℕ) : ∫ μ in Ioi 0, φ i (m * μ) * φ j μ = T.scale j * w i j m :=
    integral_trapezoid_mul_trapezoid (pos j)
  have sheets (τ τ') (m : ℕ) : ∫ μ in Ioi 0, T.trapezoidSum h τ (m * μ) * T.trapezoidSum h τ' μ =
      ∑ i with T.sheet i = τ, ∑ j with T.sheet j = τ', h i * h j * T.scale j * w i j m := by
    simp only [mul_assoc _ (T.scale _), ← pair, ← integral_const_mul]
    rw [← Finset.sum_product', ← integral_finsetSum _ fun _ _ => (integrable _ _ m).const_mul _]
    simp [trapezoidSum, Finset.sum_mul_sum, Finset.sum_product, φ, mul_mul_mul_comm (h _)]
  have summable (σ i j) : Summable fun m => Λ σ m * w i j m :=
    summable_of_ne_finset_zero (s := .Iic ⌊2 * q * (T.scale i / T.scale j)⌋₊) fun m => by
      contrapose!
      exact fun ne => Finset.mem_Iic.2 <| Nat.le_floor <| (div_le_iff₀ (div_pos (pos i) (pos j))).1
        (le_of_autocorrelation_ne_zero (right_ne_zero_of_mul ne))
  have series (σ) : HasSum (fun m : ℕ => Λ σ m * correlation (T.trapezoidSum h) (.mulLeft σ) m)
      (∑ τ, ∑ i with T.sheet i = τ, ∑ j with T.sheet j = σ * τ,
        h i * h j * T.scale j * ∑' m, Λ σ m * w i j m) := by
    simp only [correlation, sheets, Finset.mul_sum, mul_left_comm (Λ _ _)]
    exact hasSum_sum fun _ _ => hasSum_sum fun i _ => hasSum_sum fun j _ =>
      (summable σ i j).hasSum.mul_left _
  simp only [primeSide, (series _).tsum_eq]
  simp [Finset.sum_filter, ← Finset.sum_comm (s := .univ (α := Fin N)) (t := .univ (α := G)),
    ← mul_inv_eq_iff_eq_mul, w]

def PrimeSideLEDegrees (h h' : Fin N → ℝ) (C : ℝ) : Prop :=
  primeSide Λ (T.trapezoidSum h) ≤ degreeProduct (T.trapezoidSum h') +
    C * ∑ i, T.scale i * h' i ^ 2 * T.rate i

variable {T Λ h h'} in
theorem PrimeSideLEDegrees.div_const (hq : 1 < q) {C : ℝ} (le : T.PrimeSideLEDegrees Λ h h' C)
    (H : ℝ) :
    T.PrimeSideLEDegrees Λ (h · / H) (h' · / H) C := by
  simp only [PrimeSideLEDegrees, primeSide_trapezoidSum, degreeProduct_trapezoidSum, hq] at *
  simpa [div_mul_eq_mul_div, ← mul_div_assoc, ← Finset.sum_div, add_div, sq, ← div_div] using
    div_le_div_of_nonneg_right le (sq_nonneg H)

end Ladder

variable [Fintype G] [Group G] {Λ : G → ℕ → ℝ}

open Classical in
def CastelnuovoSeveri (Λ : G → ℕ → ℝ) (q : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ (N : ℕ) (T : Ladder G N q) (h : Fin N → ℝ),
    (∀ i, 0 < h i) → T.PrimeSideLEDegrees Λ h h C

theorem Ladder.primeSideLEDegrees_of_nat [DecidableEq G] (hq : 1 < q) {T : Ladder G N q} {C : ℝ}
    (A : ℝ)
    (whole : ∀ n : Fin N → ℕ, (∀ i, exp (A * ((∑ j, n j : ℝ) / n i)) ≤ n i) →
      T.PrimeSideLEDegrees Λ (n · - 1) (n ·) C)
    {h : Fin N → ℝ} (pos : ∀ i, 0 < h i) : T.PrimeSideLEDegrees Λ h h C := by
  let n (H : ℝ) (i : Fin N) := ⌈h i * H⌉₊
  let g (H : ℝ) (i : Fin N) := n H i / H
  have limit : Tendsto g atTop (𝓝 h) :=
    tendsto_pi_nhds.2 fun i => tendsto_nat_ceil_mul_div_atTop (pos i).le
  have large (i) : ∀ᶠ H in atTop, exp (A * ((∑ j, g H j) / g H i)) ≤ n H i := by
    have ratio : ContinuousAt (fun g : Fin N → ℝ => -exp (A * ((∑ j, g j) / g i))) h := by
      fun_prop (disch := exact (pos i).ne')
    have grows : Tendsto (fun H => (n H i : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_ceil _) (tendsto_id.const_mul_atTop (pos i))
    filter_upwards [(grows.atTop_add (ratio.tendsto.comp limit)).eventually_ge_atTop 0] with H
    exact sub_nonneg.1
  have scaled : ∀ᶠ H in atTop, T.PrimeSideLEDegrees Λ (g H · - H⁻¹) (g H) C := by
    filter_upwards [eventually_all.2 large, eventually_ne_atTop 0] with H large ne
    simp only [g, inv_eq_one_div, ← sub_div]
    refine (whole _ fun i => ?_).div_const hq H
    simpa [g, ← Finset.sum_div, div_div_div_cancel_right₀ ne] using large i
  have closed : IsClosed {p : (Fin N → ℝ) × ℝ | T.PrimeSideLEDegrees Λ (p.1 · - p.2) p.1 C} := by
    simp only [PrimeSideLEDegrees, primeSide_trapezoidSum, degreeProduct_trapezoidSum, hq]
    exact isClosed_le (by fun_prop) (by fun_prop)
  simpa using closed.mem_of_tendsto (limit.prodMk_nhds tendsto_inv_atTop_zero) scaled

end ExplicitFormula
