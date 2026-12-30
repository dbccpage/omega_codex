import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Exterior
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset
open scoped ContDiff ComplexConjugate

variable {n : ℕ} (e : Bool)

section Polynomials

variable {R S : Type*} [Ring R] [Ring S] (z h g : R)

def quot : ℕ → R
  | 0 => 0
  | k + 1 => (z - h) * quot k + (k + 1) • (-h) ^ k

def chern (k : ℕ) : R := complete (z - h - h) (-((z - h) * h) - g) k

def rest : ℕ → R
  | 0 => 0
  | 1 => 0
  | k + 2 => (z - h - h) * rest (k + 1) + (z - h) * h * rest k + chern z h g k

theorem chern_eq {R : Type*} [CommRing R] (z h g : R) (k) :
    chern z h g k = (k + 1) • (-h) ^ k + z * quot z h k + g * rest z h g k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [chern, complete, quot, rest]
  | one => simp [chern, complete, quot, rest]; ring
  | more k a b =>
    simp only [chern, complete, quot, rest] at *
    linear_combination (z - h - h) * b + (z - h) * h * a

structure Graded (G : ℤ → R → S → Prop) : Prop where
  zero (k) : G k 0 0
  one : G 0 1 1
  sub {k a b c d} : G k a b → G k c d → G k (a - c) (b - d)
  mul {j k a b c d} : G j a b → G k c d → G (j + k) (a * c) (b * d)

namespace Graded

variable {z h g} {G : ℤ → R → S → Prop} (r : Graded G)
include r

theorem neg {k a b} (x : G k a b) : G k (-a) (-b) := by simpa using r.sub (r.zero k) x
theorem add {k a b c d} (x : G k a b) (y : G k c d) : G k (a + c) (b + d) := by simpa using r.sub x (r.neg y)
theorem times {j k l a b c d} (x : G j a b) (y : G k c d) (e : j + k = l := by omega) : G l (a * c) (b * d) := e ▸ r.mul x y

variable {z' h' g' : S} (x : G 1 z z') (y : G 1 h h') (t : G 2 g g')

include y in
theorem pow (k : ℕ) : G k ((k + 1) • (-h) ^ k) ((k + 1) • (-h') ^ k) := by
  have : G k ((-h) ^ k) ((-h') ^ k) := by
    induction k with
    | zero => simpa using r.one
    | succ k i => rw [pow_succ, pow_succ]; exact r.times i (r.neg y)
  induction k + 1 with
  | zero => simpa using r.zero k
  | succ l i => rw [succ_nsmul, succ_nsmul]; exact r.add i this

include x y

theorem quot (k : ℕ) : G (k - 1) (quot z h k) (quot z' h' k) := by
  induction k with
  | zero => exact r.zero _
  | succ k i => exact r.add (r.times (r.sub x y) i) (by simpa only [Nat.cast_succ, add_sub_cancel_right] using r.pow y k)

include t

theorem chern (k : ℕ) : G k (chern z h g k) (chern z' h' g' k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact r.one
  | one => exact r.sub (r.sub x y) y
  | more k a b => exact r.sub (r.times (r.sub (r.sub x y) y) b) (r.times (r.sub (r.neg (r.mul (r.sub x y) y)) t) a)

theorem rest (k : ℕ) : G (k - 2) (rest z h g k) (rest z' h' g' k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact r.zero _
  | one => exact r.zero _
  | more k a b =>
    exact r.add (r.add (r.times (r.sub (r.sub x y) y) b) (r.times (r.mul (r.sub x y) y) a)) (by simpa using r.chern x y t k)

end Graded

theorem graded_hom (f : R →+* S) : Graded fun _ a b => f a = b := by constructor <;> intros <;> simp [*]

end Polynomials

def smoothLogDeriv : ℕ → ℝ → ℝ
  | 0 => fun t => Real.log (t ^ 2 + expNegInvGlue (1 - t)) / 2
  | k + 1 => deriv (smoothLogDeriv k)

theorem contDiff_smoothLogDeriv (k) : ContDiff ℝ ∞ (smoothLogDeriv k) := by
  induction k with
  | zero =>
    refine (ContDiff.log ((contDiff_id.pow 2).add (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))) fun t => ne_of_gt ?_).div_const 2
    rcases lt_or_ge t 1 with l | l
    · exact add_pos_of_nonneg_of_pos (sq_nonneg t) (expNegInvGlue.pos_of_pos (sub_pos.2 l))
    · exact add_pos_of_pos_of_nonneg (pow_pos (one_pos.trans_le l) 2) (expNegInvGlue.nonneg _)
  | succ k i => exact (contDiff_infty_iff_deriv.1 i).2

theorem smoothLogDeriv_eq : (∀ t > 1, smoothLogDeriv 0 t = Real.log t) ∧ (∀ t > 1, smoothLogDeriv 1 t = t⁻¹) ∧ (∀ t > 1, smoothLogDeriv 2 t = -t⁻¹ ^ 2) ∧
    ∀ t > 1, smoothLogDeriv 3 t = 2 * t⁻¹ ^ 3 := by
  have s {k} {F F' : ℝ → ℝ} (a : ∀ t > 1, smoothLogDeriv k t = F t) (d : ∀ t ≠ 0, HasDerivAt F (F' t) t) : ∀ t > 1, smoothLogDeriv (k + 1) t = F' t :=
    fun t l => ((d t (by linarith)).congr_of_eventuallyEq ((lt_mem_nhds l).mono a)).deriv
  have a : ∀ t > 1, smoothLogDeriv 0 t = Real.log t := fun t l => by simp [smoothLogDeriv, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 l.le)]
  have b := s a fun _ => Real.hasDerivAt_log
  have c := s (F' := fun t => -t⁻¹ ^ 2) b fun _ h => by simpa using hasDerivAt_inv h
  exact ⟨a, b, c, s c fun t h => ((hasDerivAt_inv h).pow 2).neg.congr_deriv (by simp; ring)⟩

def sqC (u : Fin n → Coef n) : Coef n := ∑ i, (u i).bar false * (u i).bar true

theorem sqC_apply (u : Fin n → Coef n) (x) : sqC u x = (len (u · x) ^ 2 : ℝ) := by simp [sqC, len_sq, mul_comm]

def rho (x : Point n) : ℝ := len (βC · x) * len x.2.1

theorem rho_sq (x : Point n) : (sqC βC * sqC pC : Coef n) x = (rho x ^ 2 : ℝ) := by simp [sqC_apply, rho, mul_pow]

theorem smooth_comp {h : Coef n} {r : Point n → ℝ} {F : ℝ → ℝ} (a : ∀ x, h x = r x) (f : ∀ x ∈ dom n, ContDiffAt ℝ ∞ F (r x)) :
    Smooth fun x => (F (r x) : ℂ) := fun x hx => Complex.ofRealCLM.contDiff.contDiffAt.comp x ((f x hx).comp x
  (by simpa [Function.comp_def, a] using Complex.reCLM.contDiff.contDiffAt.comp x (h.smooth x hx)))

def smoothLogCoef (k : ℕ) : Coef n := .of (fun x => smoothLogDeriv k (rho x ^ 2)) (smooth_comp rho_sq fun _ _ => (contDiff_smoothLogDeriv k).contDiffAt)

def logNormSqCoef : Coef n := .of (fun x => Real.log (len x.2.1 ^ 2))
  (smooth_comp (sqC_apply pC) fun _ hx => Real.contDiffAt_log.2 (pow_pos (len_pos hx.1) 2).ne')

def contact (u : Fin n → Coef n) : FormOperator n := ∑ i, mul ((u i).bar e) * dm e ((pC i).bar e)

def bott (u : Fin n → Coef n) : FormOperator n := mul (smoothLogCoef 1) * (contact false u * contact true u)

def sC (i : Fin n) : Coef n := βC i - yC * dualP i

def fubiniStudyForm : FormOperator n := ddc (mul logNormSqCoef)

def ddcSmoothLogForm : FormOperator n := ddc (mul (smoothLogCoef 0))

def gammaF : FormOperator n := ddc (bott sC)

def thom : FormOperator n := chern ddcSmoothLogForm fubiniStudyForm gammaF (n - 1)

def potential : FormOperator n := mul (smoothLogCoef 0) * quot ddcSmoothLogForm fubiniStudyForm (n - 1) + bott sC * rest ddcSmoothLogForm fubiniStudyForm gammaF (n - 1)

theorem isForm_contact (u : Fin n → Coef n) : IsForm 1 (contact e u) := .sum fun _ => (isForm_one_wedgeDifferential ..).times _
theorem isForm_bott (u : Fin n → Coef n) : IsForm 2 (bott u) := ((isForm_contact ..).mul (isForm_contact ..)).times _

theorem differential_smoothLogCoef (k) : dm e (smoothLogCoef k : Coef n) = mul (smoothLogCoef (k + 1)) * dm e (sqC βC * sqC pC) :=
  differential_comp₂ e (F := smoothLogDeriv k) (F' := smoothLogDeriv (k + 1)) rho_sq (fun _ => rfl) (fun _ => rfl)
    fun _ _ => ((contDiff_smoothLogDeriv k).differentiable (by simp) _).hasDerivAt

theorem commute_del_ddc (B : FormOperator n) : Commute (del e) (ddc B) := by
  have s (e) (W : Forms n) : del e (del e W) = 0 := LinearMap.congr_fun (sq_of_ac (ac_del_del e e)) W
  have a (W : Forms n) : del true (del false W) = -del false (del true W) :=
    eq_neg_of_add_eq_zero_left (LinearMap.congr_fun (ac_del_del true false) W)
  exact LinearMap.ext fun W => by cases e <;> simp [ddc, ac, s, a] <;> abel

theorem thom_eq : (thom : FormOperator n) = (n - 1 + 1) • (-fubiniStudyForm) ^ (n - 1) + ddc potential := by
  have r : Graded fun _ (a _ : FormOperator n) => ∀ e, Commute (del e) a :=
    ⟨by simp, by simp, fun a b e => (a e).sub_right (b e), fun a b e => (a e).mul_right (b e)⟩
  have m (A : FormOperator n) {B} (c : ∀ e, Commute (del e) B) : ddc (A * B) = ddc A * B := by
    have (e) (W : Forms n) : del e (B W) = B (del e W) := LinearMap.congr_fun (c e) W
    exact LinearMap.ext fun W => by simp [ddc, ac, this]
  have a : ∀ e, Commute (del e) (quot ddcSmoothLogForm fubiniStudyForm (n - 1) : FormOperator n) := r.quot (z' := 0) (h' := 0) (commute_del_ddc · _) (commute_del_ddc · _) _
  have b : ∀ e, Commute (del e) (rest ddcSmoothLogForm fubiniStudyForm gammaF (n - 1) : FormOperator n) :=
    r.rest (z' := 0) (h' := 0) (g' := 0) (commute_del_ddc · _) (commute_del_ddc · _) (commute_del_ddc · _) _
  rw [potential, ddc_add, m _ a, m _ b, ← add_assoc]
  let S := Subring.centralizer {B : FormOperator n | ∃ k, IsForm (2 * k + 2) B}
  let c {B : FormOperator n} {k} (b : IsForm (2 * k + 2) B) : Subring.center S :=
    ⟨⟨B, fun A ⟨_, a⟩ => by simpa [pow_add] using IsForm.swap a b⟩,
      Subring.mem_center_iff.2 fun A => Subtype.ext (A.2 B ⟨k, b⟩).symm⟩
  let f := S.subtype.comp (Subring.center S).subtype
  have := congrArg f (chern_eq (c ((IsForm.coef (smoothLogCoef 0)).isForm_ddc (k := 0))) (c ((IsForm.coef logNormSqCoef).isForm_ddc (k := 0)))
    (c ((isForm_bott sC).isForm_ddc (k := 1))) (n - 1))
  have h := graded_hom f
  rwa [h.chern rfl rfl rfl, map_add, map_add, map_mul, map_mul, h.pow rfl, h.quot rfl rfl, h.rest rfl rfl rfl] at this

theorem del_thom : Commute (del e) (thom : FormOperator n) :=
  Graded.chern (G := fun _ (a _ : FormOperator n) => Commute (del e) a) (z' := 0) (h' := 0) (g' := 0)
    ⟨by simp, by simp, .sub_right, .mul_right⟩ (commute_del_ddc e _) (commute_del_ddc e _) (commute_del_ddc e _) _

end FormsAsCovers.Infinity.Thom
