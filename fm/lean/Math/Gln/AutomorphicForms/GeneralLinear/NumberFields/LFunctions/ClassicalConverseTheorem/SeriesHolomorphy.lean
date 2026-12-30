import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.BesselWhittakerMellinTransform

open Filter Complex MeasureTheory Set
open scoped Real Topology

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Series
open ContinuousLinearMap (fst snd)

structure Fam (k : ℕ → ℂ → ℂ) : Prop where
  deriv : ∀ j w, 0 < w.re → HasDerivAt (k j) (-2 * π * k (j + 1) w) w
  le : ∀ j, ∀ h > 0, ∃ C, ∀ w : ℂ, h ≤ w.re → ‖k j w‖ ≤ C * Real.exp (-(2 * π) * w.re)
def Sub (a : ℤ → ℂ) : Prop := ∀ δ > (0 : ℝ), Summable fun n : ℤ => ‖a n‖ * Real.exp (-δ * |(n : ℝ)|)
def Tame (a : ℤ → ℂ) : Prop := a 0 = 0 ∧ Sub a

lemma sub_one : Sub 1 := fun δ hδ => by
  have : Summable fun n : ℕ => Real.exp (-δ * n) := by simpa [mul_comm] using Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hδ)
  exact .of_nat_of_neg (by simpa using this) (by simpa using this)

lemma Sub.mul {a b : ℤ → ℂ} (ha : Sub a) (c : ℝ) (h : ∀ n, ‖b n‖ ≤ c * (|(n : ℝ)| * ‖a n‖)) : Tame b := by
  refine ⟨by simpa using h 0, fun δ hδ => .of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ((ha (δ / 2) (half_pos hδ)).mul_left (|c| * (2 / δ)))⟩
  have e : |(n : ℝ)| ≤ 2 / δ * Real.exp (δ / 2 * |(n : ℝ)|) := by
    have := Real.add_one_le_exp (δ / 2 * |(n : ℝ)|)
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
  calc _ ≤ |c| * (2 / δ * Real.exp (δ / 2 * |(n : ℝ)|) * ‖a n‖) * Real.exp (-δ * |(n : ℝ)|) := by
        refine mul_le_mul_of_nonneg_right ((h n).trans ?_) (Real.exp_pos _).le
        gcongr; exact le_abs_self c
    _ = _ := by rw [show -(δ / 2) * |(n : ℝ)| = δ / 2 * |(n : ℝ)| + -δ * |(n : ℝ)| by ring, Real.exp_add]; ring

lemma sub_pow (m : ℕ) : Sub fun n => (n : ℂ) ^ m := by
  induction m with
  | zero => simp only [pow_zero]; exact sub_one
  | succ m ih => exact (ih.mul 1 fun n => by simp [pow_succ']).2

def dx (a : ℤ → ℂ) (n : ℤ) : ℂ := 2 * π * I * n * a n
def dy (a : ℤ → ℂ) (n : ℤ) : ℂ := -2 * π * (|(n : ℝ)| : ℝ) * a n
lemma Tame.dx {a : ℤ → ℂ} (ha : Tame a) : Tame (dx a) := ha.2.mul (2 * |π|) fun n => by simp [Series.dx, mul_assoc]
lemma Tame.dy {a : ℤ → ℂ} (ha : Tame a) : Tame (dy a) := ha.2.mul (2 * |π|) fun n => by simp [Series.dy, mul_assoc]

variable (k : ℕ → ℂ → ℂ) (a : ℤ → ℂ) (j : ℕ)
def T (n : ℤ) (p : ℂ × ℂ) : ℂ := a n * k j ((|(n : ℝ)| : ℝ) * p.2) * exp (2 * π * I * n * p.1)
def S (p : ℂ × ℂ) : ℂ := ∑' n, T k a j n p
def U (δ : ℝ) : Set (ℂ × ℂ) := {p | δ < p.2.re - |p.1.im|}
lemma U_open (δ : ℝ) : IsOpen (U δ) := isOpen_lt continuous_const (by fun_prop)
lemma U_half {p : ℂ × ℂ} (hp : p ∈ U 0) : ∃ δ > 0, p ∈ U δ := ⟨_, half_pos hp, half_lt_self (a := p.2.re - |p.1.im|) hp⟩
lemma U_real (x : ℝ) {y : ℝ} (hy : 0 < y) : ((x : ℂ), (y : ℂ)) ∈ U 0 := by simpa [U]

variable {k a} (hk : Fam k) (ha : Tame a)
include hk ha
lemma T_le {δ : ℝ} (hδ : 0 < δ) : ∃ u : ℤ → ℝ, Summable u ∧ ∀ n, ∀ p ∈ U δ, ‖T k a j n p‖ ≤ u n := by
  obtain ⟨C, hC⟩ := hk.le j δ hδ
  refine ⟨_, (ha.2 (2 * π * δ) (by positivity)).mul_left |C|, fun n p hp => ?_⟩
  by_cases n0 : n = 0
  · simp [T, n0, ha.1]
  have n1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs n0
  have hp : δ < p.2.re - |p.1.im| := hp
  have := abs_nonneg p.1.im
  have b := hC ((|(n : ℝ)| : ℝ) * p.2) (by rw [re_ofReal_mul]; nlinarith)
  rw [re_ofReal_mul] at b
  have e : (2 * π * I * n * p.1).re = -(2 * π) * (n * p.1.im) := by simp; ring
  rw [T, norm_mul, norm_mul, norm_exp, e, mul_left_comm |C|, mul_assoc ‖a n‖]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans ?_) (norm_nonneg _)
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
  have h1 := neg_abs_le (n * p.1.im)
  rw [abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left hp.le (abs_nonneg (n : ℝ))
  have : δ * |(n : ℝ)| ≤ |(n : ℝ)| * p.2.re + n * p.1.im := by linarith
  have := mul_le_mul_of_nonneg_left this Real.pi_pos.le
  linarith

lemma hasSum {p : ℂ × ℂ} (hp : p ∈ U 0) : HasSum (T k a j · p) (S k a j p) := by
  obtain ⟨δ, hδ, h⟩ := U_half hp
  obtain ⟨u, hu, H⟩ := T_le j hk ha hδ
  exact (Summable.of_norm_bounded hu fun n => H n p h).hasSum

lemma T_deriv (n : ℤ) {p : ℂ × ℂ} (hp : p ∈ U 0) :
    HasFDerivAt (T k a j n) (T k (dx a) j n p • fst ℂ ℂ ℂ + T k (dy a) (j + 1) n p • snd ℂ ℂ ℂ) p := by
  by_cases n0 : n = 0
  · have : T k a j n = fun _ => 0 := by ext; simp [T, n0, ha.1]
    rw [this]
    exact (hasFDerivAt_const _ _).congr_fderiv (by simp [T, n0, dx, dy])
  have n1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs n0
  have hp : 0 < p.2.re - |p.1.im| := hp
  have := abs_nonneg p.1.im
  have b := (hk.deriv j ((|(n : ℝ)| : ℝ) * p.2) (by rw [re_ofReal_mul]; nlinarith)).comp_hasFDerivAt p ((hasFDerivAt_snd (𝕜 := ℂ) (p := p)).const_mul ((|(n : ℝ)| : ℝ) : ℂ))
  refine ((b.const_mul (a n)).mul ((hasFDerivAt_fst (𝕜 := ℂ) (p := p)).const_mul (2 * π * I * n : ℂ)).cexp).congr_fderiv ?_
  simp only [smul_smul, T, dx, dy, Function.comp]
  congr 2 <;> ring

lemma S_deriv {p : ℂ × ℂ} (hp : p ∈ U 0) :
    HasFDerivAt (S k a j) (S k (dx a) j p • fst ℂ ℂ ℂ + S k (dy a) (j + 1) p • snd ℂ ℂ ℂ) p := by
  obtain ⟨δ, hδ, h⟩ := U_half hp
  obtain ⟨u, hu, H⟩ := T_le j hk ha.dx hδ
  obtain ⟨v, hv, H'⟩ := T_le (j + 1) hk ha.dy hδ
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.1 (U_open δ) p h
  refine (hasFDerivAt_tsum_of_isPreconnected (hu.add hv) Metric.isOpen_ball (convex_ball p r).isPreconnected
    (fun n q hq => T_deriv j hk ha n (hδ.trans (sub hq))) (fun n q hq => ?_) (Metric.mem_ball_self hr) (hasSum j hk ha hp).summable (Metric.mem_ball_self hr)).congr_fderiv
    (((hasSum j hk ha.dx hp).smul_const _).add ((hasSum (j + 1) hk ha.dy hp).smul_const _)).tsum_eq
  refine norm_add_le_of_le ?_ ?_ <;> rw [norm_smul]
  · exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans (H n q (sub hq))
  · exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans (H' n q (sub hq))

lemma S_smooth (m : ℕ) : ContDiffOn ℂ m (S k a j) (U 0) := by
  induction m generalizing a j with
  | zero => exact contDiffOn_zero.2 fun p hp => (S_deriv j hk ha hp).continuousAt.continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen (U_open 0)]
    exact ⟨fun p hp => (S_deriv j hk ha hp).differentiableAt.differentiableWithinAt, by simp,
      (((ih j ha.dx).smul contDiffOn_const).add ((ih (j + 1) ha.dy).smul contDiffOn_const)).congr fun p hp => (S_deriv j hk ha hp).fderiv⟩

lemma S_analytic {X Y : ℂ → ℂ} {x : ℂ} (hX : AnalyticAt ℂ X x) (hY : AnalyticAt ℂ Y x) (h : (X x, Y x) ∈ U 0) : AnalyticAt ℂ (fun z => S k a j (X z, Y z)) x := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [(hX.prod hY).eventually_analyticAt, (hX.prod hY).continuousAt ((U_open 0).mem_nhds h)] with z h1 h2
  exact (S_deriv j hk ha h2).differentiableAt.comp z h1.differentiableAt

lemma S_x (x : ℝ) {y : ℝ} (hy : 0 < y) : HasDerivAt (fun x : ℝ => S k a j (x, y)) (S k (dx a) j (x, y)) x := by
  have := ((S_deriv j hk ha (U_real x hy)).comp_hasDerivAt (f := fun z : ℂ => (z, (y : ℂ))) (x : ℂ) ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).comp_ofReal
  exact this.congr_deriv (by simp)
lemma S_y (x : ℝ) {y : ℝ} (hy : 0 < y) : HasDerivAt (fun y : ℝ => S k a j (x, y)) (S k (dy a) (j + 1) (x, y)) y := by
  have := ((S_deriv j hk ha (U_real x hy)).comp_hasDerivAt (f := fun z : ℂ => ((x : ℂ), z)) (y : ℂ) ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).comp_ofReal
  exact this.congr_deriv (by simp)

end GeneralLinearForms.ClassicalNewforms.Series
