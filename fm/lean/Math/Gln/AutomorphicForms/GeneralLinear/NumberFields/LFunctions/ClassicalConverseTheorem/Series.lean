import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.SeriesHolomorphy
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.Statement

open Filter Complex MeasureTheory Set
open scoped Real Topology

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Series
open Bessel Maass.Automorphic.Series
open UpperHalfPlane hiding I

lemma card_divisors_le (n : ℕ) : (n.divisors.card : ℝ) ≤ 2 * √n := by
  have a : (n.divisors.filter fun d => d * d ≤ n).card ≤ n.sqrt := by
    refine (Finset.card_le_card (t := Finset.Icc 1 n.sqrt) fun d hd => ?_).trans (by simp)
    rw [Finset.mem_filter] at hd
    exact Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hd.1, Nat.le_sqrt.2 hd.2⟩
  have b : (n.divisors.filter fun d => ¬d * d ≤ n).card ≤ (n.divisors.filter fun d => d * d ≤ n).card := by
    refine Finset.card_le_card_of_injOn (n / ·) (fun d hd => ?_) fun d hd e he h => ?_
    · simp only [Finset.coe_filter, mem_ofPred, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨⟨e, rfl⟩, h0⟩, h⟩ := hd
      rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul h0))]
      exact ⟨⟨Dvd.intro_left _ rfl, h0⟩, Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_left (not_le.1 h)).le⟩
    · simp only [Finset.coe_filter, mem_ofPred, Nat.mem_divisors] at hd he h
      rw [← Nat.div_div_self hd.1.1 hd.1.2, h, Nat.div_div_self he.1.1 he.1.2]
  have c := Finset.card_filter_add_card_filter_not (s := n.divisors) fun d => d * d ≤ n
  have d : (n.divisors.card : ℝ) ≤ 2 * n.sqrt := by exact_mod_cast (by omega)
  exact d.trans (by gcongr; exact Real.nat_sqrt_le_real_sqrt)

lemma norm_sym {β : Multiset ℂ} (h2 : β.card ≤ 2) (h : ∀ z ∈ β, ‖z‖ ≤ 1) (j : ℕ) : ‖(sym j β).sum‖ ≤ j + 1 := by
  classical
  have one (s : Multiset β.ToType) : ‖(s.map (·.1)).prod‖ ≤ 1 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih => rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) ih).trans (h _ Multiset.coe_mem)
  refine (norm_sum_le_of_le _ fun s _ => one s.1).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Sym.card_sym_eq_multichoose, Multiset.card_coe, nsmul_eq_mul, mul_one]
  norm_cast
  generalize β.card = n at h2
  interval_cases n
  · cases j <;> simp
  · simp
  · simp

variable {κ : ArchimedeanType} (D : Datum κ)
lemma b_le {n : ℕ} (hn : n ≠ 0) : ‖D.b n‖ ≤ 2 * √n := by
  obtain ⟨_, _, _, h⟩ := D.out
  refine le_trans ?_ (card_divisors_le n)
  rw [Datum.b, Finsupp.prod, norm_prod, Nat.card_divisors hn]; push_cast
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp =>
    have := h.roots ⟨p, Nat.prime_of_mem_primeFactors hp⟩
    norm_sym this.1 (fun z hz => (this.2 z hz).2) _
lemma c_zero : D.c 0 = 0 := by simp [Datum.c]
lemma c_le (n : ℤ) : ‖D.c n‖ ≤ 2 := by
  by_cases n0 : n = 0
  · simp [n0, c_zero]
  have := Int.natAbs_ne_zero.2 n0
  rw [Datum.c, norm_div, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by split_ifs <;> simp)).trans (b_le D this)

def kf : ArchimedeanType → ℕ → ℂ → ℂ | .hol _ => fun _ w => exp (-2 * π * w) | .maass t => K t
def ex : ArchimedeanType → ℕ | .hol w => w | .maass _ => 0
lemma fam : Fam (kf κ) := by
  cases κ with
  | hol w => exact ⟨fun _ w _ => ((hasDerivAt_id w).const_mul _).cexp.congr_deriv (by simp [kf, mul_comm]), fun _ _ _ => ⟨1, fun w _ => by simp [kf, norm_exp]⟩⟩
  | maass t => exact ⟨fun j _ => K_deriv t j, fun j _ => K_le t j⟩
lemma W_kf (y : ℝ) : (κ.W y : ℂ) = √y ^ (ex κ + 1) * kf κ 0 y := by
  cases κ with
  | hol w => simp [ArchimedeanType.W, ex, kf]
  | maass t => simp [W_eq, ex, kf]

def a (n : ℤ) : ℂ := D.c n * (√|(n : ℝ)| : ℝ) ^ (ex κ + 1)
lemma tame : Tame (a D) := (sub_pow (ex κ)).mul 2 fun n => by
  rw [a, norm_mul, norm_pow, norm_pow, norm_intCast, ← pow_succ', norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  · exact c_le D n
  · refine Real.sqrt_le_iff.2 ⟨abs_nonneg _, ?_⟩
    exact_mod_cast Int.le_self_sq _

lemma hasSum_F (z : ℍ) : HasSum (fun n : ℤ => D.c n * κ.W (|(n : ℝ)| * z.im) * exp (2 * π * I * n * z.re)) (√z.im ^ (ex κ + 1) * S (kf κ) (a D) 0 (z.re, z.im)) := by
  convert (hasSum 0 fam (tame D) (U_real z.re z.im_pos)).mul_left ((√z.im : ℂ) ^ (ex κ + 1)) using 2 with n
  rw [W_kf, Real.sqrt_mul (abs_nonneg _)]
  simp only [T, a, ofReal_mul]; ring
lemma sq_ne {y : ℝ} (hy : 0 < y) : (√y : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hy).ne'
lemma f_eq {z : ℂ} (hz : 0 < z.im) : D.f (ofComplex z) = √z.im ^ (ex κ + 1) * S (kf κ) (a D) 0 (z.re, z.im) / (√z.im : ℂ) ^ κ.k := by
  rw [Datum.f, (hasSum_F D _).tsum_eq, ofComplex_apply_of_im_pos hz]; rfl
lemma expands : Expands κ D.f D.c := ⟨c_zero D, ⟨2, c_le D⟩, fun z => by
  rw [Datum.f, mul_div_cancel₀ _ (zpow_ne_zero _ (sq_ne z.im_pos))]; exact (hasSum_F D z).summable.hasSum⟩

lemma bound {h : ℝ} (hh : 0 < h) : ∃ C, ∀ z : ℍ, h ≤ z.im → ‖D.f z‖ * √z.im ^ κ.k ≤ C := by
  obtain ⟨C, hC⟩ := W_bound κ
  refine ⟨_, fun z hz => le_trans (le_of_eq ?_) (((expands D).2.2 z).norm_le_of_bounded ((sub_one h hh).mul_left (2 * |C|)).hasSum fun n => ?_)⟩
  · rw [norm_mul, norm_zpow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  by_cases n0 : n = 0
  · simp [n0, c_zero]
  have n1 : (0 : ℝ) < |(n : ℝ)| := by positivity
  have e : (2 * π * I * n * z.re : ℂ).re = 0 := by simp
  rw [norm_mul, norm_mul, norm_exp, e, Real.exp_zero, mul_one, Pi.one_apply, norm_one, one_mul, mul_assoc, norm_real]
  refine mul_le_mul (c_le D n) ((hC _ (mul_pos n1 z.im_pos)).trans (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _))) (norm_nonneg _) two_pos.le
  nlinarith

lemma analytic {X Y : ℂ → ℂ} {x : ℝ} (hX : AnalyticAt ℂ X x) (hY : AnalyticAt ℂ Y x) {g : ℝ → ℂ} (h1 : ∀ x : ℝ, (g x).re = X x) (h2 : ∀ x : ℝ, (g x).im = Y x)
    (h3 : ∀ x, 0 < (g x).im) : AnalyticAt ℝ (fun x => D.f (ofComplex (g x))) x := by
  have r : AnalyticAt ℝ (fun x : ℝ => (x : ℂ)) x := ofRealCLM.analyticAt x
  have i : AnalyticAt ℝ (fun x => (g x).im) x := by
    have : AnalyticAt ℝ (fun x : ℝ => (Y x).re) x := (reCLM.analyticAt _).comp (hY.restrictScalars.comp r)
    simpa only [← h2, ofReal_re] using this
  have s : AnalyticAt ℝ (fun x => (√(g x).im : ℂ)) x :=
    (ofRealCLM.analyticAt _).comp (AnalyticAt.comp (g := fun y => √y) (Real.contDiffAt_sqrt (h3 x).ne').analyticAt i)
  have A := (S_analytic 0 (fam (κ := κ)) (tame D) hX hY (h1 x ▸ h2 x ▸ U_real _ (h3 x))).restrictScalars.comp r
  simp only [f_eq D (h3 _), h1, h2]
  exact ((s.pow _).mul A).div (s.zpow (sq_ne (h3 x))) (zpow_ne_zero _ (sq_ne (h3 x)))

lemma sol_hol {w : ℕ} (D : Datum (.hol w)) : Sol (.hol w) D.f := by
  refine UpperHalfPlane.mdifferentiable_iff.2 fun z hz => ?_
  have := (S_analytic 0 (fam (κ := .hol w)) (tame D) (X := fun s => s - z.im * I) (Y := fun _ => z.im) (x := z) (by fun_prop) (by fun_prop) (by simpa [U] using hz)).differentiableAt
  have e (s : ℂ) (hs : 0 < s.im) : (D.f ∘ ofComplex) s = S (kf (.hol w)) (a D) 0 (s - z.im * I, z.im) := by
    rw [Function.comp, f_eq D hs, show (ArchimedeanType.hol w).k = (ex (.hol w) + 1 : ℕ) from rfl, zpow_natCast, mul_div_cancel_left₀ _ (pow_ne_zero _ (sq_ne hs))]
    refine tsum_congr fun n => ?_
    by_cases n0 : 0 < n
    · simp only [T, kf, mul_assoc (a D n), ← exp_add, abs_of_pos (Int.cast_pos.2 n0 : (0 : ℝ) < n), ofReal_intCast]
      congr 2
      linear_combination 2 * π * I * n * Complex.re_add_im s + 2 * π * n * (z.im - s.im) * I_mul_I
    · have : (ArchimedeanType.hol w).k ≠ 0 := by simp only [ArchimedeanType.k]; omega
      simp [T, a, Datum.c, n0, this]
  exact this.differentiableWithinAt.congr e (e z hz)

lemma sol_maass {t : ℝ} (D : Datum (.maass t)) : Sol (.maass t) D.f := by
  have F : Fam (K t) := fam (κ := .maass t)
  have A := tame D
  have e (s : ℂ) (hs : 0 < s.im) : (D.f ∘ ofComplex) s = √s.im * S (K t) (a D) 0 (s.re, s.im) := by
    rw [Function.comp, f_eq D hs]; simp [ArchimedeanType.k, ex, kf]
  generalize a D = b at A e
  have sm : IsSmooth (D.f ∘ ofComplex) := contDiffOn_infty.2 fun m => by
    have i := imCLM.contDiff (n := m)
    refine ContDiffOn.congr (ContDiffOn.mul (ofRealCLM.contDiff.comp_contDiffOn (i.contDiffOn.sqrt fun s hs => ne_of_gt hs)) ?_) e
    exact ((S_smooth 0 F A m).restrict_scalars ℝ).comp ((ofRealCLM.contDiff.comp reCLM.contDiff).prodMk (ofRealCLM.contDiff.comp i)).contDiffOn fun s hs => U_real _ hs
  refine ⟨sm, fun z => ?_⟩
  rw [show D.f z = (D.f ∘ ofComplex) z by simp]
  generalize D.f ∘ ofComplex = G at e sm
  have e' (x y : ℝ) (hy : 0 < y) : G (x + y * I) = √y * S (K t) b 0 (x, y) := by simpa using e (x + y * I) (by simpa)
  have two (v : ℂ) : fderiv ℝ (fderiv ℝ G) z v v = along v (along v G) z := by
    have := (hasFDerivAt_fderiv ((sm.contDiffAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos)).of_le (by norm_cast))).clm_apply (hasFDerivAt_const v (z : ℂ))
    unfold along; rw [this.fderiv]; simp
  have x1 (x y : ℝ) (hy : 0 < y) : along 1 G (x + y * I) = √y * S (K t) (dx b) 0 (x, y) :=
    (sm.re hy x).unique (by simp only [e' _ y hy]; exact (S_x 0 F A x hy).const_mul _)
  have y1 (x y : ℝ) (hy : 0 < y) : along I G (x + y * I) = √y / (2 * y) * S (K t) b 0 (x, y) + √y * S (K t) (dy b) 1 (x, y) :=
    (sm.im hy x).unique (((sqrt_deriv hy).mul (S_y 0 F A x hy)).congr_of_eventuallyEq ((lt_mem_nhds hy).mono (e' x)))
  rw [laplacian_eq, two, two, ← z.re_add_im]
  have hy := z.im_pos
  generalize z.re = x
  generalize z.im = y at hy
  have y0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [((sm.along 1).re hy x).unique (by simp only [x1 _ y hy]; exact (S_x 0 F A.dx x hy).const_mul _), e' x y hy,
    ((sm.along I).im hy x).unique ((((((sqrt_deriv hy).div ((hasDerivAt_id y).ofReal_comp.const_mul 2) (by simpa using hy.ne')).mul (S_y 0 F A x hy)).add
      ((sqrt_deriv hy).mul (S_y 1 F A.dy x hy)))).congr_of_eventuallyEq ((lt_mem_nhds hy).mono (y1 x)))]
  have u := U_real x hy
  have := (((((hasSum 0 F A.dx.dx u).add (hasSum 2 F A.dy.dy u)).mul_left ((y : ℂ) ^ 2)).add ((hasSum 1 F A.dy u).mul_left (y : ℂ))).add
    ((hasSum 0 F A u).mul_left ((t : ℂ) ^ 2))).unique (by
      convert hasSum_zero with n
      by_cases n0 : n = 0
      · simp [T, dx, dy, n0, A.1]
      have k := K_eqn t (w := (|(n : ℝ)| : ℝ) * y) (by rw [re_ofReal_mul, ofReal_re]; positivity)
      have s : ((|(n : ℝ)| : ℝ) : ℂ) ^ 2 = n ^ 2 := by exact_mod_cast sq_abs n
      simp only [T, dx, dy]
      linear_combination (b n * exp (2 * π * I * n * x)) * (k + (2 * π * y) ^ 2 * K t 0 ((|(n : ℝ)| : ℝ) * y) * (s + n ^ 2 * I_mul_I)))
  simp only [id, Pi.div_apply, zero_add, Nat.reduceAdd, ofReal_one]
  field_simp
  linear_combination (-16 * √y : ℂ) * this

end GeneralLinearForms.ClassicalNewforms.Series

open GeneralLinearForms.ClassicalNewforms.Series in
theorem GeneralLinearForms.ClassicalNewforms.s_series : GeneralLinearForms.ClassicalNewforms.ForAllData GeneralLinearForms.ClassicalNewforms.St_series := fun κ D => by
  refine ⟨expands D, by cases κ; exacts [sol_hol D, sol_maass D], fun h => bound D, fun y hy x => ⟨?_, ?_⟩⟩
  · exact analytic D (X := id) (Y := fun _ => y) analyticAt_id analyticAt_const (by simp) (by simp) (by simpa)
  · have Q := D.pos
    have p (x : ℝ) : 0 < D.Q * (x ^ 2 + y ^ 2) := by positivity
    have p' : (D.Q * (x ^ 2 + y ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (p x).ne'
    have e (x : ℝ) : (-1 / (D.Q * (x + y * I)) : ℂ) = (-x / (D.Q * (x ^ 2 + y ^ 2)) : ℝ) + (y / (D.Q * (x ^ 2 + y ^ 2)) : ℝ) * I := by
      have a : (D.Q * (x ^ 2 + y ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (p x).ne'
      have b : (x + y * I : ℂ) ≠ 0 := fun h => hy.ne' (by simpa using congrArg im h)
      push_cast
      rw [div_mul_eq_mul_div, ← add_div, div_eq_div_iff (mul_ne_zero (left_ne_zero_of_mul a) b) a]
      linear_combination (-D.Q * y ^ 2 : ℂ) * I_mul_I
    refine analytic D (X := fun z => -z / (D.Q * (z ^ 2 + y ^ 2))) (Y := fun z => y / (D.Q * (z ^ 2 + y ^ 2))) (by fun_prop (disch := exact p')) (by fun_prop (disch := exact p'))
      (fun x => ?_) (fun x => ?_) fun x => ?_ <;> simp only [e, add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero, mul_one, add_zero, zero_add]
    · push_cast; rfl
    · push_cast; rfl
    · exact div_pos hy (p x)
