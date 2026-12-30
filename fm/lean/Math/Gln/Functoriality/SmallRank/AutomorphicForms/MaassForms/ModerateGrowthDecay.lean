import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.LaplacianInvariance
import Gln.Functoriality.SmallRank.Statements.MaassForms.ModerateGrowth
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.LaplacianCalculus
section
open Set Filter Topology
namespace MaassForm
theorem mono_of {w w' : ℝ → ℝ} {y0 : ℝ} (h : ∀ y, y0 ≤ y → HasDerivAt w (w' y) y)
    (h0 : ∀ y, y0 ≤ y → 0 ≤ w' y) {a b : ℝ} (ha : y0 ≤ a) (hab : a ≤ b) : w a ≤ w b :=
  monotoneOn_of_deriv_nonneg (convex_Ici y0) (fun y hy => (h y hy).continuousAt.continuousWithinAt)
    (fun y hy => (h y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [(h y (interior_subset hy)).deriv]; exact h0 y (interior_subset hy))
    ha (ha.trans hab) hab
theorem decay_real {u u1 u2 : ℝ → ℝ} {y0 μ C : ℝ} {A : ℕ} (hμ : 0 < μ)
    (d1 : ∀ y, y0 ≤ y → HasDerivAt u (u1 y) y) (d2 : ∀ y, y0 ≤ y → HasDerivAt u1 (u2 y) y)
    (h : ∀ y, y0 ≤ y → μ ^ 2 * u y ≤ u2 y) (g : ∀ y, y0 ≤ y → u y ≤ C * y ^ A) {y : ℝ} (hy : y0 ≤ y) :
    u y * Real.exp (μ * y) ≤ u y0 * Real.exp (μ * y0) := by
  have e (c y : ℝ) : HasDerivAt (fun y => Real.exp (c * y)) (Real.exp (c * y) * c) y := by
    simpa using ((hasDerivAt_id y).const_mul c).exp
  have key : ∀ t, y0 ≤ t → u1 t + μ * u t ≤ 0 := by
    intro t ht
    by_contra hp
    push Not at hp
    set δ := (u1 t + μ * u t) * Real.exp (-μ * t) with hδ
    have δ0 : 0 < δ := mul_pos hp (Real.exp_pos _)
    have m1 : ∀ s, t ≤ s → δ ≤ (u1 s + μ * u s) * Real.exp (-μ * s) := fun s hs =>
      mono_of (w := fun s => (u1 s + μ * u s) * Real.exp (-μ * s))
        (fun s hs => ((d2 s hs).add ((d1 s hs).const_mul μ)).mul (e (-μ) s))
        (fun s hs => by
          have := mul_nonneg (sub_nonneg.2 (h s hs)) (Real.exp_pos (-μ * s)).le
          simp only [Pi.add_apply]
          nlinarith) ht hs
    have m2 : ∀ s, t ≤ s → u t * Real.exp (μ * t) - δ / (2 * μ) * Real.exp (2 * μ * t) ≤
        u s * Real.exp (μ * s) - δ / (2 * μ) * Real.exp (2 * μ * s) := fun s hs =>
      mono_of (y0 := t) (w := fun s => u s * Real.exp (μ * s) - δ / (2 * μ) * Real.exp (2 * μ * s))
        (fun s hs => ((d1 s (ht.trans hs)).mul (e μ s)).sub ((e (2 * μ) s).const_mul _))
        (fun s hs => by
          have h1 := mul_le_mul_of_nonneg_right (m1 s hs) (Real.exp_pos (2 * μ * s)).le
          rw [mul_assoc (u1 s + μ * u s), ← Real.exp_add, show -μ * s + 2 * μ * s = μ * s by ring] at h1
          have h2 : δ / (2 * μ) * (Real.exp (2 * μ * s) * (2 * μ)) = δ * Real.exp (2 * μ * s) := by
            field_simp
          rw [h2]; nlinarith) le_rfl hs
    set c := u t * Real.exp (μ * t) - δ / (2 * μ) * Real.exp (2 * μ * t)
    have t1 : Tendsto (fun s : ℝ => C * (s ^ (A : ℝ) * Real.exp (-μ * s)) - c * Real.exp (-(2 * μ) * s))
        atTop (𝓝 (C * 0 - c * 0)) :=
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A μ hμ).const_mul C).sub
        ((by simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (2 * μ) (by positivity) :
          Tendsto (fun s : ℝ => Real.exp (-(2 * μ) * s)) atTop (𝓝 0)).const_mul c)
    have : δ / (2 * μ) ≤ C * 0 - c * 0 := ge_of_tendsto t1 (by
      filter_upwards [eventually_ge_atTop t] with s hs
      have h1 := mul_le_mul_of_nonneg_right (g s (ht.trans hs)) (Real.exp_pos (μ * s)).le
      have h2 := mul_le_mul_of_nonneg_right
        (show δ / (2 * μ) * Real.exp (2 * μ * s) ≤ C * s ^ A * Real.exp (μ * s) - c by linarith [m2 s hs])
        (Real.exp_pos (-(2 * μ) * s)).le
      rw [mul_assoc, ← Real.exp_add, show 2 * μ * s + -(2 * μ) * s = 0 by ring, Real.exp_zero, mul_one,
        sub_mul, mul_assoc _ (Real.exp _), ← Real.exp_add,
        show μ * s + -(2 * μ) * s = -μ * s by ring] at h2
      rw [Real.rpow_natCast, ← mul_assoc]; exact h2)
    have : 0 < δ / (2 * μ) := by positivity
    linarith
  have := mono_of (w := fun s => -(u s * Real.exp (μ * s))) (fun s hs => ((d1 s hs).mul (e μ s)).neg)
    (fun s hs => by
      have := mul_nonpos_of_nonpos_of_nonneg (key s hs) (Real.exp_pos (μ * s)).le
      nlinarith) le_rfl hy
  linarith
theorem decay {a a1 q : ℝ → ℂ} {y0 μ C : ℝ} {A : ℕ} (hμ : 0 < μ)
    (d1 : ∀ y, y0 ≤ y → HasDerivAt a (a1 y) y) (d2 : ∀ y, y0 ≤ y → HasDerivAt a1 (q y * a y) y)
    (h : ∀ y, y0 ≤ y → μ ^ 2 ≤ 2 * (q y).re) (g : ∀ y, y0 ≤ y → ‖a y‖ ≤ C * y ^ A) {y : ℝ}
    (hy : y0 + 1 ≤ y) : ‖a y‖ ≤ ‖a y0‖ * Real.exp (-μ / 2) := by
  have R (b : ℝ → ℂ) (b' : ℂ) (y) (h : HasDerivAt b b' y) :
      HasDerivAt (fun y => (b y).re) b'.re y ∧ HasDerivAt (fun y => (b y).im) b'.im y :=
    ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h, Complex.imCLM.hasFDerivAt.comp_hasDerivAt y h⟩
  have n (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have := decay_real (u := fun y => (a y).re * (a y).re + (a y).im * (a y).im)
    (u1 := fun y => 2 * ((a1 y).re * (a y).re + (a1 y).im * (a y).im))
    (u2 := fun y => 2 * (((q y * a y).re * (a y).re + (a1 y).re * (a1 y).re) +
      ((q y * a y).im * (a y).im + (a1 y).im * (a1 y).im))) (y0 := y0) (C := C ^ 2) (A := 2 * A) hμ
    (fun y hy => by
      obtain ⟨r, i⟩ := R _ _ _ (d1 y hy)
      exact ((r.mul r).add (i.mul i)).congr_deriv (by ring))
    (fun y hy => by
      obtain ⟨r, i⟩ := R _ _ _ (d1 y hy)
      obtain ⟨r', i'⟩ := R _ _ _ (d2 y hy)
      exact ((r'.mul r).add (i'.mul i)).const_mul 2)
    (fun y hy => by
      have := mul_le_mul_of_nonneg_right (h y hy)
        (add_nonneg (mul_self_nonneg (a y).re) (mul_self_nonneg (a y).im))
      simp only [Complex.mul_re, Complex.mul_im]
      nlinarith [mul_self_nonneg (a1 y).re, mul_self_nonneg (a1 y).im])
    (fun y hy => by
      rw [← n, mul_comm 2 A, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (g y hy) 2) (y := y) (by linarith)
  simp only [← n] at this
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  have e1 : Real.exp (-μ / 2) ^ 2 = Real.exp (-μ) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (μ * y0) ≤ Real.exp (-μ) * Real.exp (μ * y) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  rw [mul_pow, e1]
  refine le_of_mul_le_mul_right (this.trans ?_) (Real.exp_pos (μ * y))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left e2 (sq_nonneg _)
end MaassForm
end
section
open UpperHalfPlane Filter Topology Set MeasureTheory Real
open scoped ContDiff
noncomputable section
namespace MaassForm
def pt (f : ℍ → ℂ) (x y : ℝ) : ℂ := f (ofComplex (x + y * Complex.I))
theorem im_pt (x y : ℝ) : ((x : ℂ) + y * Complex.I).im = y := by simp
variable {f : ℍ → ℂ}
theorem pt_fd (h : IsSmoothOnUpperHalfPlane f) (u : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) {c : ℝ → ℂ} {t : ℝ}
    (hc : HasDerivAt c u t) (e : c t = x + y * Complex.I) :
    HasDerivAt (fun s => f (ofComplex (c s))) (pt (dd u f) x y) t := by
  have hw : 0 < ((x : ℂ) + y * Complex.I).im := by rwa [im_pt]
  have d := ((h.at hw).differentiableAt (by simp)).hasFDerivAt
  have := d.comp_hasDerivAt_of_eq t hc e.symm
  rw [← dd_comp_ofComplex_eq_fderiv h u hw] at this
  exact this
theorem pt_x (h : IsSmoothOnUpperHalfPlane f) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => pt f x y) (pt (dd 1 f) x y) x :=
  pt_fd h 1 x hy (by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (y * Complex.I)) rfl
theorem pt_y (h : IsSmoothOnUpperHalfPlane f) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => pt f x y) (pt (dd Complex.I f) x y) y :=
  pt_fd h _ x hy (by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)) rfl
theorem continuousOn_coordinates_upperHalfPlane (h : IsSmoothOnUpperHalfPlane f) : ContinuousOn (fun p : ℝ × ℝ => pt f p.1 p.2) {p | 0 < p.2} :=
  h.continuousOn.comp (f := fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) (by fun_prop)
    fun p hp => by simpa using hp
theorem pt_cont (h : IsSmoothOnUpperHalfPlane f) {y : ℝ} (hy : 0 < y) : Continuous fun x => pt f x y :=
  continuous_iff_continuousAt.2 fun x => (pt_x h x hy).continuousAt
theorem pt_bd (h : IsSmoothOnUpperHalfPlane f) (a b : ℝ) {c d : ℝ} (hc : 0 < c) :
    ∃ B, ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, ‖pt f x y‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := c) (b := d))).exists_bound_of_continuousOn
    ((continuousOn_coordinates_upperHalfPlane h).mono fun p hp => hc.trans_le hp.2.1)
  exact ⟨B, fun x hx y hy => hB (x, y) ⟨hx, hy⟩⟩
variable {T : ℝ}
def co (T : ℝ) (n : ℤ) (f : ℍ → ℂ) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..T, fourier (-n) (x : AddCircle T) * pt f x y
theorem four_cont (n : ℤ) : Continuous fun x : ℝ => fourier n (x : AddCircle T) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_fourier T n x).continuousAt
theorem four_norm (n : ℤ) (x : AddCircle T) : ‖fourier n x‖ = 1 := Circle.norm_coe _
theorem co_y (h : IsSmoothOnUpperHalfPlane f) (hT : 0 < T) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (co T n f) (co T n (dd Complex.I f) y) y := by
  obtain ⟨B, hB⟩ := pt_bd (h.dd Complex.I) 0 T (half_pos hy) (d := y + 1)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y x => fourier (-n) (x : AddCircle T) * pt f x y)
    (F' := fun y x => fourier (-n) (x : AddCircle T) * pt (dd Complex.I f) x y)
    (s := Icc (y / 2) (y + 1)) (bound := fun _ => B) (Icc_mem_nhds (by linarith) (by linarith))
    ((lt_mem_nhds hy).mono fun t ht => ((four_cont _).mul (pt_cont h ht)).aestronglyMeasurable)
    (((four_cont _).mul (pt_cont h hy)).intervalIntegrable _ _)
    ((four_cont _).mul (pt_cont (h.dd _) hy)).aestronglyMeasurable
    (.of_forall fun x hx t ht => ?_) intervalIntegrable_const
    (.of_forall fun x _ t ht => (pt_y h x ((half_pos hy).trans_le ht.1)).const_mul _)).2
  rw [norm_mul, four_norm, one_mul]
  rw [uIoc_of_le hT.le] at hx
  exact hB x ⟨hx.1.le, hx.2⟩ t ht
def Per (T : ℝ) (f : ℍ → ℂ) : Prop := ∀ x y, 0 < y → pt f (x + T) y = pt f x y
theorem Per.dd (h : IsSmoothOnUpperHalfPlane f) (p : Per T f) : Per T (dd 1 f) := fun x y hy => by
  have h1 := (pt_x h (x + T) hy).comp_add_const x T
  simp only [p _ y hy] at h1
  exact h1.unique (pt_x h x hy)
theorem co_x (h : IsSmoothOnUpperHalfPlane f) (p : Per T f) (n : ℤ) {y : ℝ} (hy : 0 < y) (_hT : 0 < T) :
    co T n (dd 1 f) y = 2 * π * Complex.I * n / T * co T n f y := by
  have c : Continuous fun x : ℝ => -2 * π * Complex.I * n / T * fourier (-n) (x : AddCircle T) :=
    continuous_const.mul (four_cont _)
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := T)
    (fun x _ => hasDerivAt_fourier_neg T n x) (fun x _ => pt_x h x hy) (c.intervalIntegrable _ _)
    ((pt_cont (h.dd 1) hy).intervalIntegrable _ _)
  have e : pt f T y = pt f 0 y := by simpa using p 0 y hy
  have e2 : ((T : ℝ) : AddCircle T) = ((0 : ℝ) : AddCircle T) := by simp
  rw [e, e2, sub_self, zero_sub] at this
  rw [co, this, co, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  congr 1; ext x; ring
theorem fourierCoefficient_second_deriv_im (h : IsSmoothOnUpperHalfPlane f) (p : Per T f) {lam : ℂ} (e : ∀ z, hyperbolicLaplacian f z = lam * f z) (n : ℤ) {y : ℝ}
    (hy : 0 < y) (hT : 0 < T) : co T n (dd Complex.I (dd Complex.I f)) y =
      (((2 * π * n / T) ^ 2 : ℝ) - lam / y ^ 2) * co T n f y := by
  have y0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have k (x : ℝ) : pt (dd Complex.I (dd Complex.I f)) x y = -lam / y ^ 2 * pt f x y - pt (dd 1 (dd 1 f)) x y := by
    have := e (ofComplex (x + y * Complex.I))
    rw [hyperbolicLaplacian, ← coe_im, coe_ofComplex_of_im_pos (by rwa [im_pt]), im_pt] at this
    unfold pt
    field_simp
    linear_combination -this
  have s : co T n (dd Complex.I (dd Complex.I f)) y = -lam / y ^ 2 * co T n f y - co T n (dd 1 (dd 1 f)) y := by
    unfold co
    rw [← intervalIntegral.integral_const_mul]
    refine Eq.trans ?_ (intervalIntegral.integral_sub
      ((continuous_const.mul ((four_cont _).mul (pt_cont h hy))).intervalIntegrable _ _)
      (((four_cont _).mul (pt_cont ((h.dd 1).dd 1) hy)).intervalIntegrable _ _))
    congr 1; ext x; rw [k]; ring
  rw [s, co_x (h.dd 1) (p.dd h) n hy hT, co_x h p n hy hT]
  push_cast
  linear_combination (-(2 * π * n / T) ^ 2 * co T n f y) * Complex.I_sq
theorem co_le (hT : 0 < T) (n : ℤ) {y B : ℝ} (hB : ∀ x ∈ Icc 0 T, ‖pt f x y‖ ≤ B) :
    ‖co T n f y‖ ≤ B * T := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := B)
    (f := fun x => fourier (-n) (x : AddCircle T) * pt f x y) fun x hx => by
      rw [uIoc_of_le hT.le] at hx
      rw [norm_mul, four_norm, one_mul]; exact hB x ⟨hx.1.le, hx.2⟩
  rwa [sub_zero, abs_of_pos hT] at this
theorem bdd_top (h : IsSmoothOnUpperHalfPlane f) (hT : 0 < T) (p : Per T f) {lam : ℂ} (e : ∀ z, hyperbolicLaplacian f z = lam * f z)
    (z0 : ∀ y, 0 < y → ∫ x in (0 : ℝ)..T, pt f x y = 0) {C : ℝ} {A : ℕ}
    (g : ∀ x y, 1 ≤ y → ‖pt f x y‖ ≤ C * y ^ A) :
    ∃ Y B : ℝ, ∀ x y, Y ≤ y → ‖pt f x y‖ ≤ B := by
  have : Fact (0 < T) := ⟨hT⟩
  have pi0 := pi_pos
  obtain ⟨y0, h1, h2⟩ : ∃ y0 : ℝ, 1 ≤ y0 ∧ 2 * ‖lam‖ ≤ (2 * π / T) ^ 2 * y0 :=
    ⟨max 1 (2 * ‖lam‖ / (2 * π / T) ^ 2), le_max_left _ _, by
      rw [← div_le_iff₀' (by positivity)]; exact le_max_right _ _⟩
  set D := C * y0 ^ A * T
  have D0 : 0 ≤ D := (norm_nonneg _).trans (co_le hT 0 fun x _ => g x y0 h1)
  have key : ∀ y, y0 + 1 ≤ y → ∀ n : ℤ, ‖co T n f y‖ ≤ D * Real.exp (-(π / T) * |(n : ℝ)|) := by
    intro y hy n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [co, z0 y (by linarith), D0]
    have n1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have := decay (a := co T n f) (μ := 2 * π / T * |(n : ℝ)|) (y0 := y0) (C := C * T) (A := A)
      (q := fun y => ((2 * π * n / T) ^ 2 : ℝ) - lam / y ^ 2) (by positivity)
      (fun t ht => co_y h hT n (by linarith))
      (fun t ht => fourierCoefficient_second_deriv_im h p e n (by linarith) hT ▸ co_y (h.dd _) hT n (by linarith))
      (fun t ht => by
        have t0 : 0 < t := by linarith
        have r : (lam / t ^ 2).re ≤ ‖lam‖ / y0 := by
          refine (Complex.re_le_norm _).trans ?_
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg t0.le]
          exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (by nlinarith)
        have r2 : 2 * (‖lam‖ / y0) ≤ (2 * π / T) ^ 2 := by
          rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; exact h2
        have r3 : (2 * π / T) ^ 2 ≤ (2 * π / T) ^ 2 * (n : ℝ) ^ 2 :=
          le_mul_of_one_le_right (sq_nonneg _) (by rw [← sq_abs]; nlinarith)
        rw [Complex.sub_re, Complex.ofReal_re, mul_pow, sq_abs,
          show (2 * π * n / T) ^ 2 = (2 * π / T) ^ 2 * (n : ℝ) ^ 2 by ring]
        linarith)
      (fun t ht => (co_le hT n fun x _ => g x t (by linarith)).trans_eq (by ring)) hy
    refine this.trans (mul_le_mul (co_le hT n fun x _ => g x y0 h1) (le_of_eq ?_) (Real.exp_pos _).le D0)
    congr 1; ring
  have sm : Summable fun n : ℤ => 1 / T * (D * Real.exp (-(π / T) * |(n : ℝ)|)) := by
    have := (Real.summable_exp_nat_mul_iff (a := -(π / T))).2 (by rw [neg_lt_zero]; positivity)
    refine ((Summable.of_nat_of_neg ?_ ?_).mul_left D).mul_left _ <;> simpa [mul_comm] using this
  refine ⟨y0 + 1, ∑' n : ℤ, 1 / T * (D * Real.exp (-(π / T) * |(n : ℝ)|)), fun x y hy => ?_⟩
  have yp : 0 < y := by linarith
  have per : Function.Periodic (fun x => pt f x y) T := fun x => p x y yp
  let G : C(AddCircle T, ℂ) := ⟨per.lift, (pt_cont h yp).quotient_liftOn' _⟩
  have c (n : ℤ) : ‖fourierCoeff G n‖ ≤ 1 / T * (D * Real.exp (-(π / T) * |(n : ℝ)|)) := by
    rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (key y hy n) (by positivity)
  have hs := has_pointwise_sum_fourier_series_of_summable (f := G) (.of_norm_bounded sm c) (x : AddCircle T)
  exact hs.norm_le_of_bounded sm.hasSum fun n => by rw [norm_smul, four_norm, mul_one]; exact c n
end MaassForm
end
end
section
open UpperHalfPlane CongruenceSubgroup Set Matrix
open scoped MatrixGroups
namespace MaassForm
theorem ofComplex_add_eq_vadd (x t : ℝ) {y : ℝ} (hy : 0 < y) :
    ofComplex (((x + t : ℝ) : ℂ) + y * Complex.I) = t +ᵥ ofComplex (x + y * Complex.I) := by
  ext1
  rw [coe_vadd, coe_ofComplex_of_im_pos (by rwa [im_pt]), coe_ofComplex_of_im_pos (by rwa [im_pt])]
  push_cast; ring
theorem pt_self (f : ℍ → ℂ) (w : ℍ) : pt f w.re w.im = f w := by
  rw [pt, ← coe_re, ← coe_im, Complex.re_add_im, ofComplex_apply]
variable {Γ : Subgroup SL(2, ℤ)} {lam : ℂ} {f : ℍ → ℂ}
theorem bdd_fd (hΓ : IsCongruenceSubgroup Γ) (hf : IsMaassMod Γ lam f) (g : SL(2, ℤ)) :
    ∃ B, ∀ w ∈ ModularGroup.fd, ‖f (g • w)‖ ≤ B := by
  obtain ⟨N, hN, hle⟩ := hΓ
  have m : g * ModularGroup.T ^ N * g⁻¹ ∈ Γ := hle (by simpa using conj_T_pow_mem_Gamma (N := N) g 1)
  have d : 0 < (SpecialLinearGroup.mapGL ℝ g).val.det := by
    have := (algebraMap ℤ ℝ).map_det g.val
    rw [g.det_coe, map_one] at this
    exact one_pos.trans_eq this
  have s : IsSmoothOnUpperHalfPlane fun z => f (g • z) := IsSmoothOnUpperHalfPlane.smul d hf.smooth
  have e (z) : hyperbolicLaplacian (fun z => f (g • z)) z = lam * f (g • z) := (lap_smul d hf.smooth z).trans (hf.eig _)
  obtain ⟨C, A, hC⟩ := hf.growth g
  obtain ⟨Y, B, hB⟩ := bdd_top (T := N) s (by positivity)
    (fun x y hy => by
      rw [pt, pt, ofComplex_add_eq_vadd x N hy, ← T_pow_smul,
        ← hf.inv _ m (g • ofComplex (x + y * Complex.I)), smul_smul, smul_smul,
        inv_mul_cancel_right]) e
    (fun y hy => (intervalIntegral.integral_congr fun x _ => by
      have := ofComplex_add_eq_vadd 0 x hy
      rw [zero_add] at this
      simp only [pt, this]).trans (hf.cusp g N (Nat.pos_of_ne_zero hN) m
        (ofComplex ((0 : ℝ) + y * Complex.I))))
    (C := C) (A := A) fun x y hy => by
      have i : (ofComplex (x + y * Complex.I)).im = y := by
        rw [← coe_im, coe_ofComplex_of_im_pos (by rw [im_pt]; linarith), im_pt]
      have := hC _ (i.symm ▸ hy)
      rwa [i] at this
  obtain ⟨B', hB'⟩ := pt_bd s (-(1 / 2)) (1 / 2) (c := 1 / 2) (d := Y) (by norm_num)
  refine ⟨max B B', fun w hw => ?_⟩
  rw [← pt_self (fun z => f (g • z)) w]
  rcases le_total Y w.im with h | h
  · exact (hB _ _ h).trans (le_max_left _ _)
  · have := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hw
    exact (hB' _ (abs_le.1 hw.2) _ ⟨by nlinarith [w.im_pos], h⟩).trans (le_max_right _ _)
theorem bdd_of_mod (hΓ : IsCongruenceSubgroup Γ) (hf : IsMaassMod Γ lam f) : IsMaass Γ lam f := by
  refine ⟨hf.smooth, hf.inv, hf.eig, ?_, hf.cusp, hf.ne⟩
  have : Γ.FiniteIndex := by
    obtain ⟨N, hN, h⟩ := hΓ
    have : NeZero N := ⟨hN⟩
    exact Subgroup.finiteIndex_of_le h
  choose B hB using fun q : SL(2, ℤ) ⧸ Γ => bdd_fd hΓ hf q.out⁻¹
  obtain ⟨C, hC⟩ := Finite.exists_le B
  refine ⟨C, fun z => ?_⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_out_eq_mul Γ g
  have := hB g _ hg
  rw [hγ, smul_smul, _root_.mul_inv_rev, inv_mul_cancel_right, hf.inv _ (inv_mem γ.2)] at this
  exact this.trans (hC _)
theorem selbergMod (h : Selberg) : SelbergMod := fun Γ lam f hΓ hf => h Γ lam f hΓ (bdd_of_mod hΓ hf)
theorem ramanujanMod (h : Ramanujan) : RamanujanMod := fun N χ lam f p hp a hN hpN hf ha =>
  have : NeZero N := ⟨hN⟩
  h N χ lam f p hp a hN hpN ⟨bdd_of_mod (Gamma1_is_congruence N) hf.toIsMaassMod, hf.neb⟩ ha
end MaassForm
end
