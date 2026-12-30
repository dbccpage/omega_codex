import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.Defs
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.Laplace

noncomputable section
namespace FiniteCoverTheory.Rational
open Filter Topology Maass.Automorphic.Series
open Complex (I)
open scoped Laplacian
variable {k : ℤ} {F : ℂ → ℂ} {g h : Mat} {z : ℂ}

def den (g : Mat) (z : ℂ) : ℂ := g 1 0 * z + g 1 1

def act (g : Mat) (z : ℂ) : ℂ := (g 0 0 * z + g 0 1) / den g z

def turn (k : ℤ) (F : ℂ → ℂ) (g : Mat) (z : ℂ) : ℂ := F (act g z) * (√g.det / den g z) ^ k

theorem act_im (g z) : (act g z).im = g.det * z.im / ‖den g z‖ ^ 2 := by
  rw [act, Complex.div_im, Complex.sq_norm, Matrix.det_fin_two, ← sub_div]; congr 1; simp [den]; ring

theorem den_ne (p : 0 < g.det) (y : 0 < z.im) : den g z ≠ 0 := UpperHalfPlane.denom_ne_zero (.mkOfDetNeZero g p.ne') ⟨z, y⟩

theorem act_pos (p : 0 < g.det) (y : 0 < z.im) : 0 < (act g z).im := by have := den_ne p y; rw [act_im]; positivity

theorem turn_mul (q : 0 < h.det) (y : 0 < z.im) : turn k F (g * h) z = turn k (turn k F g) h z := by
  have n := den_ne q y
  have e (i) : (g * h) i 0 * z + (g * h) i 1 = (g i 0 * act h z + g i 1) * den h z := by
    rw [add_mul, mul_assoc, act, div_mul_cancel₀ _ n]; simp [den, Matrix.mul_apply]; ring
  rw [turn, act, den, e, e, mul_div_mul_right _ _ n, Matrix.det_mul, Real.sqrt_mul' _ q.le, Complex.ofReal_mul, mul_div_mul_comm, mul_zpow, ← mul_assoc]
  rfl

theorem turn_smul {t : ℝ} (p : 0 < t) : turn k F (t • g) z = turn k F g z := by
  simp [turn, act, den, Real.sqrt_mul (sq_nonneg t), p.le, mul_assoc, ← mul_add, mul_div_mul_left, p.ne']

theorem analyticAt_act (p : 0 < g.det) (y : 0 < z.im) : AnalyticAt ℂ (act g) z :=
  .div (by fun_prop) (by unfold den; fun_prop) (den_ne p y)

theorem factor_ne (p : 0 < g.det) (y : 0 < z.im) : √g.det / den g z ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (den_ne p y)

theorem analyticAt_factor (p : 0 < g.det) (y : 0 < z.im) : AnalyticAt ℂ (fun z => (√g.det / den g z) ^ k) z :=
  (analyticAt_const.div (by unfold den; fun_prop) (den_ne p y)).zpow (factor_ne p y)

theorem I_pos : 0 < I.im := one_pos

def line (g : Mat) (i j : Fin 2) (t : ℝ) : Mat := g * (1 + t • Matrix.single i j 1)

@[simp] theorem line_zero (g i j) : line g i j 0 = g := by simp [line]

theorem hasDerivAt_entry (g i j a b) : HasDerivAt (fun t => line g i j t a b) ((g * Matrix.single i j 1 : Mat) a b) 0 := by
  simp only [line, mul_add, mul_smul_comm]; exact (hasDerivAt_mul_const _).const_add _

theorem hasDerivAt_row (g i j a) : HasDerivAt (fun t => line g i j t a 0 * I + line g i j t a 1) (g a i * ![I, 1] j) 0 :=
  (((hasDerivAt_entry g i j a 0).ofReal_comp.mul_const I).add (hasDerivAt_entry g i j a 1).ofReal_comp).congr_deriv (by fin_cases j <;> simp)

theorem hasDerivAt_den (g i j) : HasDerivAt (fun t => den (line g i j t) I) (g 1 i * ![I, 1] j) 0 := hasDerivAt_row ..

theorem hasDerivAt_det (g i j) : HasDerivAt (fun t => (line g i j t).det) (g.det * (1 : Mat) i j) 0 := by
  have d := hasDerivAt_entry g i j
  simp only [Matrix.det_fin_two]
  exact (((d 0 0).mul (d 1 1)).sub ((d 0 1).mul (d 1 0))).congr_deriv (by fin_cases i <;> fin_cases j <;> simp)

theorem eventually_pos (p : 0 < g.det) (i j) : ∀ᶠ t in 𝓝 0, 0 < (line g i j t).det :=
  (hasDerivAt_det g i j).continuousAt.tendsto.eventually_const_lt (by simpa)

theorem hasDerivAt_act (p : 0 < g.det) (i j) : HasDerivAt (fun t => act (line g i j t) I) (g.det * !![I, 1; 1, -I] i j / den g I ^ 2) 0 := by
  refine ((hasDerivAt_row g i j 0).div (hasDerivAt_den g i j) (den_ne (by simpa) I_pos)).congr_deriv ?_
  rw [line_zero, Matrix.det_fin_two]; congr 1
  fin_cases i <;> fin_cases j <;> simp [den] <;> grind [Complex.I_sq]

theorem hasDerivAt_factor (k : ℤ) (p : 0 < g.det) (i j) : HasDerivAt (fun t => (√(line g i j t).det / den (line g i j t) I) ^ k)
    (k * ((1 : Mat) i j / 2 - g 1 i * ![I, 1] j / den g I) * (√g.det / den g I) ^ k) 0 := by
  have n := den_ne p I_pos
  have m := factor_ne p I_pos
  have d := ((hasDerivAt_det g i j).sqrt (by simpa using p.ne')).ofReal_comp.fun_div (hasDerivAt_den g i j) (by simpa)
  refine ((hasDerivAt_zpow k _ (.inl m)).comp_of_eq 0 d (by simp)).congr_deriv ?_
  have r := (div_ne_zero_iff.1 m).1
  rw [line_zero, zpow_sub_one₀ m]; push_cast
  rw [show (g.det : ℂ) = (√g.det : ℝ) ^ 2 by exact_mod_cast (Real.sq_sqrt p.le).symm]; field_simp

theorem der_turn (p : 0 < g.det) (d : DifferentiableAt ℝ F (act g I)) (i j) : der i j (turn k F · I) g =
    (fderiv ℝ F (act g I) (g.det * !![I, 1; 1, -I] i j / den g I ^ 2) + F (act g I) * (k * ((1 : Mat) i j / 2 - g 1 i * ![I, 1] j / den g I))) *
      (√g.det / den g I) ^ k :=
  ((d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_act p i j) (by simp)).mul (hasDerivAt_factor k p i j)).deriv.trans (by
    simp only [Function.comp, line_zero]; ring)

def laplace (k : ℤ) (F : ℂ → ℂ) : ℂ := Δ F I + k * (fderiv ℝ F I I - I * fderiv ℝ F I 1) + k / 2 * (k / 2 - 1) * F I

variable (smooth : ∀ {z : ℂ}, 0 < z.im → ContDiffAt ℝ 2 F z)
include smooth

theorem casimir_one : ∑ i, ∑ j, der i j (der j i (turn k F · I)) 1 = 2 * laplace k F := by
  have p : 0 < (1 : Mat).det := by simp
  have n : den 1 I = 1 := by simp [den]
  have o : act 1 I = I := by simp [act, n]
  have a (i j) := (hasFDerivAt_fderiv (smooth I_pos)).comp_hasDerivAt_of_eq 0 (hasDerivAt_act p i j) (by simp [o])
  have b (i j) := ((hasDerivAt_det 1 i j).ofReal_comp.mul_const (!![I, 1; 1, -I] j i)).fun_div ((hasDerivAt_den 1 i j).fun_pow 2) (by simp [n])
  have c (i j) := ((smooth I_pos).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_act p i j) (by simp [o])
  have d (i j) := ((((hasDerivAt_entry 1 i j 1 j).ofReal_comp.mul_const (![I, 1] i)).fun_div (hasDerivAt_den 1 i j) (by simp [n])).const_sub
    ((1 : Mat) j i / 2 : ℂ)).const_mul (k : ℂ)
  have e (i j) : der i j (der j i (turn k F · I)) 1 = _ :=
    (((((a i j).clm_apply (b i j)).fun_add ((c i j).fun_mul (d i j))).fun_mul (hasDerivAt_factor k p i j)).congr_of_eventuallyEq
      ((eventually_pos p i j).mono fun t q => der_turn q ((smooth (act_pos q I_pos)).differentiableAt two_ne_zero) j i)).deriv
  have two : fderiv ℝ F I (I * 2) = fderiv ℝ F I I * 2 := by simp [mul_two]
  simp only [e, Function.comp, line_zero, n, o, Fin.sum_univ_two, laplace, laplacian_eq]
  simp [mul_comm 2 I, two]; ring

theorem casimir_turn (p : 0 < g.det) : ∑ i, ∑ j, der i j (der j i (turn k F · I)) g = 2 * laplace k (turn k F g) := by
  rw [← casimir_one (F := turn k F g) fun y => ((smooth (act_pos p y)).comp _ ((analyticAt_act p y).contDiffAt.restrict_scalars ℝ)).mul
    ((analyticAt_factor p y).contDiffAt.restrict_scalars ℝ)]
  have {Φ Ψ : Mat → ℂ} (e : ∀ h : Mat, 0 < h.det → Φ (g * h) = Ψ h) (i j) (h : Mat) (q : 0 < h.det) : der i j Φ (g * h) = der i j Ψ h :=
    EventuallyEq.deriv_eq ((eventually_pos q i j).mono fun t q => (congrArg Φ (mul_assoc ..)).trans (e _ q))
  refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
  rw [← this (this (Φ := (turn k F · I)) (fun _ q => turn_mul q I_pos) j i) i j 1 (by simp), mul_one]

theorem smooth_turn {g : Fin 2 → Fin 2 → ℝ} (p : 0 < (Matrix.of g).det) : ContDiffAt ℝ 2 (fun A => turn k F (.of A) I) g := by
  have c : ContDiff ℝ 2 Complex.ofReal := Complex.ofRealCLM.contDiff
  have r (i) : ContDiffAt ℝ 2 (fun A : Fin 2 → Fin 2 → ℝ => A i 0 * I + A i 1) g := by fun_prop
  have n := (r 1).inv (den_ne p I_pos)
  have d : ContDiffAt ℝ 2 (fun A => (Matrix.of A).det) g := by simp only [Matrix.det_fin_two, Matrix.of_apply]; fun_prop
  have w := ((analyticAt_id (𝕜 := ℂ)).zpow (n := k) (factor_ne p I_pos)).contDiffAt (n := 2) |>.restrict_scalars ℝ
  have x := ContDiffAt.comp (f := fun A => √(Matrix.of A).det / den (.of A) I) g w ((c.comp_contDiffAt g (d.sqrt p.ne')).mul n)
  exact (ContDiffAt.comp (f := fun A => act (.of A) I) g (smooth (act_pos p I_pos)) ((r 0).mul n)).mul x

end FiniteCoverTheory.Rational
