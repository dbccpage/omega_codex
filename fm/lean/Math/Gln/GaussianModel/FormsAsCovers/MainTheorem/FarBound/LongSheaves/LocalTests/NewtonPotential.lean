import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.ZonalHarmonics
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open MeasureTheory Real FormsAsCovers.Infinity FormsAsCovers.Infinity.Patch Metric
open scoped ContDiff

variable {φ : ℂ → ℝ} {v : ℂ} {a a' c B : ℝ}

def gaussianWeight (c a τ : ℝ) : ℝ := c * exp (-2 * τ) * exp (-(π * a * (c * exp (-2 * τ))))

theorem integral_gaussianWeight (pc : 0 < c) (p : 0 < a) : Integrable (gaussianWeight c a) ∧ ∫ τ, gaussianWeight c a τ = (2 * π)⁻¹ * a⁻¹ := by
  convert hasIntegral_pow (mul_pos pi_pos p) pc 0 using 2
  · ext; simp [gaussianWeight]
  · simp [gaussianWeight]
  · simp; field_simp

theorem integral_abs_heat_sub_heat (pc : 0 < c) (p : 0 < a) (q : 0 < a') : ∫ τ, |gaussianWeight c a τ - gaussianWeight c a' τ| = (2 * π)⁻¹ * |a⁻¹ - a'⁻¹| := by
  wlog l : a ≤ a'
  · simpa only [abs_sub_comm] using this pc q p (le_of_not_ge l)
  have e τ : |gaussianWeight c a τ - gaussianWeight c a' τ| = gaussianWeight c a τ - gaussianWeight c a' τ := abs_of_nonneg (sub_nonneg.2 (by unfold gaussianWeight; gcongr))
  simp only [e]
  rw [integral_sub (integral_gaussianWeight pc p).1 (integral_gaussianWeight pc q).1, (integral_gaussianWeight pc p).2, (integral_gaussianWeight pc q).2, abs_of_nonneg (sub_nonneg.2 (by gcongr)), mul_sub]

def potential (φ : ℂ → ℝ) (v : ℂ) (B : ℝ) : ℝ := ∫ b, φ b * (‖b - v‖ ^ 2 + B)⁻¹

theorem integrable_mul_on {g : ℂ → ℝ} (i : Integrable φ) (m : Measurable g) (l : ∀ b, φ b ≠ 0 → |g b| ≤ a) : Integrable fun b => φ b * g b :=
  (i.norm.mul_const a).mono' (i.1.mul m.aestronglyMeasurable) (.of_forall fun b => by
    by_cases z : φ b = 0
    · simp [z]
    rw [norm_mul]; gcongr; exact l b z)

theorem integrable_newton (i : Integrable φ) (p : 0 < a) (l : ∀ b, φ b ≠ 0 → a ≤ ‖b - v‖ ^ 2 + B) : Integrable fun b => φ b * (‖b - v‖ ^ 2 + B)⁻¹ :=
  integrable_mul_on (a := a⁻¹) i (by fun_prop) fun b n => by rw [abs_inv]; exact inv_anti₀ p ((l b n).trans (le_abs_self _))

theorem integral_share (i : Integrable φ) (zero : ∫ b, φ b = 0) (pc : 0 < c) (p : 0 < a) (l : ∀ b, φ b ≠ 0 → a ≤ ‖b - v‖ ^ 2 + B) (q : 0 < a') :
    letI f (τ : ℝ) := share φ v B (c * exp (-2 * τ))
    Integrable f ∧ ∫ τ, f τ = (2 * π)⁻¹ * potential φ v B ∧
      ∀ e, (∀ b, φ b ≠ 0 → |(‖b - v‖ ^ 2 + B)⁻¹ - a'⁻¹| ≤ e) → ∫ τ, ‖f τ‖ ≤ (∫ b, |φ b|) * ((2 * π)⁻¹ * e) := by
  let F (x : ℂ × ℝ) := φ x.1 * (gaussianWeight c (‖x.1 - v‖ ^ 2 + B) x.2 - gaussianWeight c a' x.2)
  have each b : Integrable (F ⟨b, ·⟩) ∧ ∫ τ, F (b, τ) = (2 * π)⁻¹ * (φ b * (‖b - v‖ ^ 2 + B)⁻¹ - φ b * a'⁻¹) ∧
      ∫ τ, ‖F (b, τ)‖ = (2 * π)⁻¹ * |φ b * (‖b - v‖ ^ 2 + B)⁻¹ - φ b * a'⁻¹| := by
    by_cases z : φ b = 0
    · simp [F, z]
    have pos := p.trans_le (l b z); have x := integral_gaussianWeight pc pos; have y := integral_gaussianWeight pc q
    refine ⟨(x.1.sub y.1).const_mul (φ b), ?_, ?_⟩ <;> simp only [F, norm_eq_abs, ← mul_sub, abs_mul, integral_const_mul]
    · rw [integral_sub x.1 y.1, x.2, y.2]; ring
    rw [integral_abs_heat_sub_heat pc pos q]; ring
  have first := integrable_newton i p l
  have both : Integrable F (.prod volume volume) := (integrable_prod_iff (i.1.comp_fst.mul (Continuous.aestronglyMeasurable (by unfold gaussianWeight; fun_prop)))).2
    ⟨.of_forall (each · |>.1), (((first.sub (i.mul_const a'⁻¹)).abs).const_mul _).congr (.of_forall (each · |>.2.2.symm))⟩
  have e τ : share φ v B (c * exp (-2 * τ)) = ∫ b, F (b, τ) := by
    simp only [F, mul_sub]
    rw [integral_sub (integrable_mul_on (a := gaussianWeight c a τ) i (by unfold gaussianWeight; fun_prop) fun b n => by
      unfold gaussianWeight; rw [abs_of_pos (by positivity)]; gcongr; exact l b n) (i.mul_const _), integral_mul_const, zero, zero_mul, sub_zero]; rfl
  simp only [e]
  refine ⟨both.integral_prod_right, ?_, fun e le => ?_⟩
  · rw [← integral_prod_symm F both, integral_prod F both]; simp only [each]
    rw [integral_const_mul, integral_sub first (i.mul_const _), integral_mul_const, zero, zero_mul, sub_zero, potential]
  refine (integral_mono both.integral_prod_right.norm both.norm.integral_prod_right fun _ => norm_integral_le_integral_norm _).trans ?_
  rw [← integral_prod_symm _ both.norm, integral_prod _ both.norm, ← integral_mul_const]
  refine integral_mono both.norm.integral_prod_left (i.abs.mul_const _) fun b => (each b).2.2.trans_le ?_
  by_cases z : φ b = 0
  · simp [z]
  grw [← mul_sub, abs_mul, le b z, mul_left_comm]

theorem dist_mem {q : ℝ} (p : 0 ≤ q) (B0 : 0 ≤ B) (e : ‖v‖ ^ 2 + B = q ^ 2) (b : ℂ) : ‖b - v‖ ^ 2 + B ∈ Set.Icc ((q - ‖b‖) ^ 2) ((q + ‖b‖) ^ 2) := by
  have := mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' (by linarith : ‖v‖ ^ 2 ≤ q ^ 2) p).2 (norm_nonneg b)
  exact ⟨by linarith [sq_le_sq.2 ((abs_norm_sub_norm_le b v).trans (le_abs_self _))], by linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le b v) 2]⟩

theorem far_le {q r : ℝ} (l : 6 / 5 ≤ q) (m : r ∈ Set.Icc 0 (9 / 8)) (k : a ∈ Set.Icc ((q - r) ^ 2) ((q + r) ^ 2)) : |a⁻¹ - (q ^ 2)⁻¹| ≤ 1024 / q ^ 3 := by
  obtain ⟨⟨r0, r1⟩, lo, hi⟩ := And.intro m k
  have q0 : 0 < q := by linarith
  have big : (q / 16) ^ 2 ≤ a := le_trans (by gcongr; linarith) lo
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) big
  grw [inv_sub_inv a0.ne' (by positivity), abs_div, abs_of_pos (a := a * _) (by positivity), show |q ^ 2 - a| ≤ 4 * q from abs_le.2 ⟨by nlinarith, by nlinarith⟩, ← big]
  exact le_of_eq (by field_simp; norm_num)

theorem summable_cube : Summable fun t : Atom 1 => (‖(t 0 : ℂ)‖ ^ 3)⁻¹ := by
  refine ((EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num)).comp_injective (i := fun t : Atom 1 => ![(t 0).re, (t 0).im])
    fun a b e => by simpa [funext_iff, Zsqrtd.ext_iff] using e).of_nonneg_of_le (fun _ => by positivity) fun t => ?_
  obtain z | ne := eq_or_ne (t 0) 0
  · simp [z]
  rw [Function.comp_apply, rpow_neg (norm_nonneg _), rpow_ofNat]
  have : ![(t 0).re, (t 0).im] ≠ 0 := by simpa [Zsqrtd.ext_iff] using ne
  gcongr
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (Fin.forall_fin_two.2 ⟨by simpa [Int.norm_eq_abs] using Complex.abs_re_le_norm (t 0),
    by simpa [Int.norm_eq_abs] using Complex.abs_im_le_norm (t 0)⟩)

theorem atom_cases {t : Atom 1} (ne : t ≠ 0) : ‖(t 0 : ℂ)‖ = 1 ∨ 7 / 5 ≤ ‖(t 0 : ℂ)‖ := by
  have : 0 < (t 0).norm := GaussianInt.norm_pos.2 (by simpa [funext_iff] using ne)
  rw [Complex.norm_def, ← GaussianInt.intCast_real_norm]
  exact (show (t 0).norm = 1 ∨ 2 ≤ (t 0).norm by omega).imp (fun e => by rw [e]; simp) fun l => le_sqrt_of_sq_le (le_trans (b := 2) (by norm_num) (mod_cast l))

structure IsDot (c : ℂ) (δ : ℝ) (φ : ℂ → ℝ) : Prop extends Bump φ where
  nonneg : 0 ≤ φ
  one : ∫ b, φ b = 1
  le {b} : φ b ≠ 0 → ‖b - c‖ ≤ δ

theorem exists_dot (c : ℂ) {δ : ℝ} (p : 0 < δ) : ∃ φ, IsDot c δ φ :=
  let f : ContDiffBump c := ⟨δ / 2, δ, half_pos p, half_lt_self p⟩
  ⟨f.normed volume, ⟨f.contDiff_normed, f.hasCompactSupport_normed⟩, f.nonneg_normed, f.integral_normed, fun n => (mem_ball_iff_norm.1 (f.support_normed_eq.subset n)).le⟩

namespace IsDot
variable {c : ℂ} {δ : ℝ} (h : IsDot c δ φ)
include h

theorem integrable : Integrable φ := h.smooth.continuous.integrable_of_hasCompactSupport h.compact

theorem mean_mem {s : Set ℝ} (B0 : 0 < B) (m : ∀ b, ‖b - c‖ ≤ δ → (‖b - v‖ ^ 2 + B)⁻¹ ∈ s) : (s = .Iic a → potential φ v B ≤ a) ∧ (s = .Ici a → a ≤ potential φ v B) := by
  have i := integrable_newton (v := v) (B := B) h.integrable B0 fun _ _ => by simp
  have e : a = ∫ b, φ b * a := by rw [integral_mul_const, h.one, one_mul]
  have key {b x y} (l : φ b ≠ 0 → x ≤ y) : φ b * x ≤ φ b * y := if z : φ b = 0 then by simp [z] else mul_le_mul_of_nonneg_left (l z) (h.nonneg b)
  constructor <;> rintro rfl
  exacts [(integral_mono i (h.integrable.mul_const a) fun b => key (m b <| h.le ·)).trans e.ge, e.trans_le (integral_mono (h.integrable.mul_const a) i fun b => key (m b <| h.le ·))]

theorem potential_le (B0 : 0 < B) (p : 0 < a) (l : ∀ b, ‖b - c‖ ≤ δ → a ≤ ‖b - v‖ ^ 2 + B) : potential φ v B ≤ a⁻¹ :=
  (h.mean_mem (s := .Iic a⁻¹) B0 fun b m => inv_anti₀ p (l b m)).1 rfl

theorem le_potential (B0 : 0 < B) (l : ∀ b, ‖b - c‖ ≤ δ → ‖b - v‖ ^ 2 + B ≤ a) : a⁻¹ ≤ potential φ v B :=
  (h.mean_mem (s := .Ici a⁻¹) B0 fun b m => inv_anti₀ (by positivity) (l b m)).2 rfl

theorem potential_nonneg (B0 : 0 ≤ B) : 0 ≤ potential φ v B := integral_nonneg fun b => mul_nonneg (h.nonneg b) (by positivity)

end IsDot

set_option maxHeartbeats 600000 in
theorem exists_units : ∃ K, ∀ {c δ φ}, IsDot c δ φ → 1 / 2 + δ ≤ ‖c‖ → ‖c‖ + δ ≤ 9 / 8 → ∃ f : ℂ → ℝ, Bump f ∧ ∫ b, f b = 0 ∧ f 0 = 0 ∧
    (∀ b, 1 / 2 ≤ ‖b‖ → f b ≠ 0 → ‖b - c‖ ≤ δ) ∧ ∀ x : Point 1,
    0 < ‖x.2.1 0 * x.2.2 0‖ → 3 / 4 ≤ ‖x.1 0 0‖ ^ 2 + ‖x.2.1 0 * x.2.2 0‖ ^ 2 → ∀ S,
    HasSum (fun u : Atom 1 => if ‖(u 0 : ℂ)‖ = 1 then potential φ (x.1 0 0 * u 0) (‖x.2.1 0 * x.2.2 0‖ ^ 2) else 0) S → |2 * π * cellGreen 1 0 (f <| · 0) x - S| ≤ K := by
  classical
  obtain ⟨ψ, fixed⟩ := exists_dot (1 / 4) (δ := 1 / 8) (by norm_num)
  refine ⟨4096 * ∑' t : Atom 1, (‖(t 0 : ℂ)‖ ^ 3)⁻¹ + 128, fun {c δ φ} dot lo hi => ?_⟩
  have small {b : ℂ} (l : ‖b - 1 / 4‖ ≤ 1 / 8) : ‖b‖ ∈ Set.Icc (1 / 8) (3 / 8) := by
    have := abs_le.1 ((abs_norm_sub_norm_le ..).trans l); norm_num at this; constructor <;> linarith [this.1, this.2]
  have on {b} (n : (φ - ψ) b ≠ 0) : ‖b‖ ∈ Set.Icc (1 / 8) (9 / 8) := by
    by_cases z : φ b = 0
    · exact Set.Icc_subset_Icc_right (by norm_num) (small (fixed.le (by simpa [z] using n)))
    have := abs_le.1 ((abs_norm_sub_norm_le ..).trans (dot.le z)); constructor <;> linarith [this.1, this.2]
  have i := dot.integrable.sub fixed.integrable
  have zero : ∫ b, (φ - ψ) b = 0 := by rw [integral_sub' dot.integrable fixed.integrable, dot.one, fixed.one, sub_self]
  have two : ∫ b, |(φ - ψ) b| ≤ 2 := (integral_mono i.abs (dot.integrable.add fixed.integrable) fun b => (abs_sub ..).trans_eq
    (congrArg₂ _ (abs_of_nonneg (dot.nonneg b)) (abs_of_nonneg (fixed.nonneg b)))).trans_eq (by rw [integral_add' dot.integrable fixed.integrable, dot.one, fixed.one]; norm_num)
  have null : (φ - ψ) 0 = 0 := by_contra fun n => absurd (on n).1 (by norm_num)
  refine ⟨φ - ψ, ⟨dot.smooth.sub fixed.smooth, dot.compact.sub fixed.compact⟩, zero, null, fun b l n => dot.le fun z => by linarith [(small (fixed.le (by simpa [z] using n : ψ b ≠ 0))).2],
    fun x pos big S sum => ?_⟩
  have ne : x.2.1 0 ≠ 0 := left_ne_zero_of_mul (norm_pos_iff.1 pos)
  obtain ⟨q, lq, eq⟩ : ∃ q ≥ 6 / 7, q ^ 2 = ‖x.1 0 0‖ ^ 2 + ‖x.2.1 0 * x.2.2 0‖ ^ 2 := ⟨√_, le_sqrt_of_sq_le (by linarith), sq_sqrt (by positivity)⟩
  have dist (s : Atom 1) := dist_mem (v := x.1 0 0 * s 0) (B := ‖x.2.1 0 * x.2.2 0 * s 0‖ ^ 2) (q := q * ‖(s 0 : ℂ)‖) (by positivity) (by positivity)
    (by simp only [norm_mul, mul_pow, eq]; ring)
  have apart (s : Atom 1) : ∃ a > 0, ∀ b, (φ - ψ) b ≠ 0 → a ≤ ‖b - x.1 0 0 * s 0‖ ^ 2 + ‖x.2.1 0 * x.2.2 0 * s 0‖ ^ 2 := by
    obtain rfl | n := eq_or_ne s 0
    · exact ⟨(1 / 8) ^ 2, by norm_num, fun b n => by simpa [-one_div, -inv_pow] using pow_le_pow_left₀ (by norm_num) (on n).1 2⟩
    have : 0 < ‖(s 0 : ℂ)‖ := by obtain l | l := atom_cases n <;> linarith
    exact ⟨_, by rw [norm_mul]; positivity, fun _ _ => le_add_of_nonneg_left (sq_nonneg _)⟩
  choose a a0 apart using apart
  have atom s {a'} := integral_share (a' := a') (c := (‖x.2.1 0‖ ^ 2)⁻¹) i zero (by positivity) (a0 s) (apart s)
  simp only [← atomTerm_eq _ ne] at atom
  have far {s : Atom 1} (l : 7 / 5 ≤ ‖(s 0 : ℂ)‖) : ∫ τ, ‖atomTerm ((φ - ψ) <| · 0) x s τ‖ ≤ (2 * π)⁻¹ * 4096 * (‖(s 0 : ℂ)‖ ^ 3)⁻¹ := by
    grw [(atom s (by positivity)).2.2 _ fun b n => far_le (by grw [← l, lq]; norm_num) ⟨norm_nonneg b, (on n).2⟩ (dist s b), two, lq]
    rw [← sub_nonneg]; ring_nf; positivity
  have : Countable GaussianInt := Function.Injective.countable (f := fun z => (z.re, z.im)) fun _ _ => by simp [Zsqrtd.ext_iff]
  have total := hasSum_integral_of_summable_integral_norm (F := atomTerm ((φ - ψ) <| · 0) x) (μ := volume) (atom · one_pos |>.1) <|
    (summable_cube.mul_left ((2 * π)⁻¹ * 4096)).of_norm_bounded_eventually <| by
      filter_upwards [Filter.eventually_cofinite_ne 0, summable_cube.tendsto_cofinite_zero.eventually_lt_const one_pos] with s n l
      exact (norm_of_nonneg (by positivity)).trans_le (far ((atom_cases n).resolve_left fun e => by simp [e] at l))
  refine le_of_eq_of_le ?_ (((total.mul_left (2 * π)).sub sum).norm_le_of_bounded ((summable_cube.hasSum.mul_left 4096).add (hasSum_ite_eq 0 128)) fun s => ?_)
  · simp only [cellGreen, cellIntegrand, cellBall, zero_add, one_smul, Pi.zero_apply, null, ite_self, sub_zero, norm_eq_abs]
  have value : 2 * π * ∫ τ, atomTerm ((φ - ψ) <| · 0) x s τ = _ := (congrArg _ (atom s one_pos).2.1).trans (mul_inv_cancel_left₀ (by positivity) _)
  obtain rfl | n := eq_or_ne s 0
  · rw [value]
    refine le_trans (b := ∫ b, |(φ - ψ) b| * 64) ?_ (by rw [integral_mul_const]; simp at two ⊢; linarith)
    simp only [Pi.zero_apply, map_zero, norm_zero, zero_ne_one, ite_false, sub_zero]
    refine norm_integral_le_of_norm_le (i.abs.mul_const _) (.of_forall fun b => ?_)
    by_cases z : (φ - ψ) b = 0
    · simp [-Pi.sub_apply, z]
    exact (norm_mul ..).trans_le (mul_le_mul_of_nonneg_left (by simp; grw [← (on z).1]; norm_num) (norm_nonneg _))
  obtain e | l := atom_cases n
  · have B0 := pow_pos pos 2
    have each {φ : ℂ → ℝ} (i : Integrable φ) := integrable_newton (v := x.1 0 0 * s 0) i B0 fun _ _ => le_add_of_nonneg_left (sq_nonneg _)
    replace dist := dist s
    simp only [norm_mul _ (s 0 : ℂ), e, mul_one] at value dist
    rw [value, ite_eq_left e, potential]; simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (each dot.integrable) (each fixed.integrable), ← potential, ← potential, sub_sub_cancel_left, norm_neg, norm_of_nonneg (fixed.potential_nonneg B0.le)]
    exact (fixed.potential_le (a := (1 / 4) ^ 2) B0 (by norm_num) fun b m => le_trans (by gcongr; linarith [(small m).2]) (dist b).1).trans (by norm_num [e, n])
  grw [ite_eq_right (by linarith), ite_eq_right n, sub_zero, norm_mul, norm_integral_le_integral_norm, far l, norm_of_nonneg (by positivity)]
  exact le_of_eq (by field_simp; ring)

def Near (c : ℂ) (r : ℝ) (x : Point 1) : Prop := ‖x.2.1 0 * x.2.2 0‖ ≤ r ∧ ∃ u : Atom 1, ‖(u 0 : ℂ)‖ = 1 ∧ ‖x.1 0 0 * u 0 - c‖ ≤ r

theorem exists_newton : ∃ K ≥ (1 : ℝ), ∀ (c : ℂ), ∀ δ > 0, 1 / 2 + δ ≤ ‖c‖ → ‖c‖ + δ ≤ 9 / 8 → ∃ f : ℂ → ℝ, Bump f ∧ ∫ b, f b = 0 ∧ f 0 = 0 ∧
    (∀ b, 1 / 2 ≤ ‖b‖ → f b ≠ 0 → ‖b - c‖ ≤ δ) ∧ ∀ x : Point 1,
    0 < ‖x.2.1 0 * x.2.2 0‖ → 3 / 4 ≤ ‖x.1 0 0‖ ^ 2 + ‖x.2.1 0 * x.2.2 0‖ ^ 2 → ∀ r ≥ δ, letI G := 2 * π * cellGreen 1 0 (f <| · 0) x
      (Near c r x → (5 * r ^ 2)⁻¹ - K ≤ G) ∧ (¬Near c (2 * r) x → G ≤ (r ^ 2)⁻¹ * K + K) := by
  obtain ⟨K₀, h⟩ := exists_units
  obtain ⟨K, one, l₁, l₂⟩ := ((Filter.eventually_ge_atTop 1).and ((Filter.eventually_ge_atTop K₀).and (Filter.eventually_ge_atTop (∑' t : Atom 1, (‖(t 0 : ℂ)‖ ^ 3)⁻¹)))).exists
  refine ⟨K, one, fun c δ δ0 lo hi => ?_⟩
  obtain ⟨φ, dot⟩ := exists_dot c δ0
  refine (h dot lo hi).imp fun f => .imp_right <| .imp_right <| .imp_right <| .imp_right fun h x pos big r le => ?_
  have B0 := pow_pos pos 2; have r0 := δ0.trans_le le
  obtain ⟨S, sum⟩ : Summable fun u : Atom 1 => if ‖(u 0 : ℂ)‖ = 1 then potential φ (x.1 0 0 * u 0) (‖x.2.1 0 * x.2.2 0‖ ^ 2) else 0 :=
    summable_zero.congr_cofinite ((summable_cube.tendsto_cofinite_zero.eventually_lt_const one_pos).mono fun _ l => (ite_eq_right fun e => by simp [e] at l).symm)
  replace h := abs_le.1 (h x pos big S sum)
  refine ⟨fun ⟨t, u, e, near⟩ => ?_, fun far => ?_⟩
  · have := le_hasSum sum u fun _ _ => ite_nonneg (dot.potential_nonneg B0.le) le_rfl
    rw [ite_eq_left e] at this
    linarith [h.1, dot.le_potential (v := x.1 0 0 * u 0) (a := 5 * r ^ 2) B0 fun b m => by grw [norm_sub_le_norm_sub_add_norm_sub b c, m, norm_sub_rev, near, t, ← le]; linarith]
  have := hasSum_le (fun u => ?_) sum (summable_cube.hasSum.mul_left (r ^ 2)⁻¹)
  · grw [l₂] at this; linarith [h.2]
  split_ifs with e
  swap; · positivity
  refine (dot.potential_le (a := r ^ 2) B0 (by positivity) fun b m => ?_).trans (by simp [e])
  obtain t | t := le_total r ‖x.2.1 0 * x.2.2 0‖
  · exact le_add_of_nonneg_of_le (sq_nonneg _) (by gcongr)
  refine le_add_of_le_of_nonneg (pow_le_pow_left₀ r0.le (not_lt.1 fun l => far ⟨by linarith, u, e, ?_⟩) 2) B0.le
  grw [norm_sub_le_norm_sub_add_norm_sub _ b, m, norm_sub_rev, l]; linarith

end FormsAsCovers.Summit.Far.Scales
