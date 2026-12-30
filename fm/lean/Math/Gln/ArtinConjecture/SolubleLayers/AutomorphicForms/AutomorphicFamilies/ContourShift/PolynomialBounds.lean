import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
noncomputable section
namespace ArtinSoluble.X.Fr.CommonShift
open Complex ArtinGalois.AW

class Sized (α : Type) where
  T : α → ℝ
  two : ∀ a, 2 ≤ T a

variable {α R S : Type} [Sized α] [NormedField R] [NormedField S] {f g : α → R}

theorem Sized.one (a : α) : 1 ≤ T a := one_le_two.trans (two a)
theorem Sized.pos (a : α) : 0 < T a := two_pos.trans_le (two a)

def Poly (f : α → R) : Prop := ∃ n : ℕ, ∀ a, ‖f a‖ ≤ Sized.T a ^ n

namespace Poly
theorem le {g : α → ℝ} (h : Poly g) (k : ∀ a, ‖f a‖ ≤ g a) : Poly f := h.imp fun _ h a => (k a).trans (le_of_abs_le (h a))
theorem norm (h : Poly f) : Poly (‖f ·‖) := by simpa only [Poly, norm_norm] using h
theorem size : Poly (Sized.T (α := α)) := ⟨1, fun a => by simp [abs_of_pos (Sized.pos a)]⟩
theorem const (c : R) : Poly fun _ : α => c :=
  (pow_unbounded_of_one_lt ‖c‖ one_lt_two).imp fun n h a => h.le.trans (pow_le_pow_left₀ zero_le_two (Sized.two a) n)
theorem mul : Poly f → Poly g → Poly fun a => f a * g a := fun ⟨n, h⟩ ⟨m, k⟩ => ⟨n + m, fun a => (norm_mul_le_of_le (h a) (k a)).trans (pow_add ..).ge⟩
theorem add : Poly f → Poly g → Poly fun a => f a + g a := fun ⟨n, h⟩ ⟨m, k⟩ => ⟨n + m + 1, fun a =>
  (norm_add_le_of_le ((h a).trans (pow_le_pow_right₀ (Sized.one a) (n.le_add_right m))) ((k a).trans (pow_le_pow_right₀ (Sized.one a) (m.le_add_left n)))).trans
    (by rw [pow_succ]; nlinarith [Sized.two a, pow_pos (Sized.pos a) (n + m)])⟩
theorem pow (h : Poly f) (n : ℕ) : Poly (f · ^ n) := by
  induction n with
  | zero => simpa using const (α := α) (1 : R)
  | succ n k => simpa only [pow_succ] using k.mul h
theorem rpow' {f e : α → ℝ} (h : Poly f) (o : ∀ a, 1 ≤ f a) (E) (k : ∀ a, e a ≤ E) : Poly fun a => f a ^ e a := (h.pow ⌈E⌉₊).le fun a => by
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (o a)) _), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (o a) ((k a).trans (Nat.le_ceil E))
theorem rpow {f : α → ℝ} (h : Poly f) (o : ∀ a, 1 ≤ f a) (E : ℝ) : Poly (f · ^ E) := h.rpow' o E fun _ => le_rfl
end Poly

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (m : ℕ)

structure Q where
  i : W.Fam
  two : 2 ≤ W.T i
  π : Fin m → B.Form
  pool : ∀ a, W.Pool c i (π a)
  x : ℝ
  lo : W.ι i ≤ x
  hi : x ≤ c.y
  t : Fin m → ℝ
  le : ∀ a, |t a| ≤ 3 * W.H c i

instance : Sized (Q W c m) := ⟨(W.T ·.i), (·.two)⟩

theorem y_le : 0 < c.y ∧ c.y ≤ 1 / 20 := by
  unfold Consts.y Consts.ϑ
  exact ⟨by positivity, div_le_div_of_nonneg_right (div_le_self zero_le_one (by simp)) (by simp)⟩

variable {W c m}

def Q.s (q : Q W c m) (a : Fin m) : ℂ := q.x + q.t a * I
@[simp] theorem Q.re (q : Q W c m) (a) : (q.s a).re = q.x := by simp [Q.s]
@[simp] theorem Q.im (q : Q W c m) (a) : (q.s a).im = q.t a := by simp [Q.s]
theorem ι_pos {i} (h : 2 ≤ W.T i) : 0 < W.ι i := one_div_pos.2 (Real.log_pos (one_lt_two.trans_le h))
theorem Q.pos (q : Q W c m) : 0 < q.x := (ι_pos q.two).trans_le q.lo
theorem poly_H : Poly fun q : Q W c m => W.H c q.i := Poly.size.rpow Sized.one _

structure Good (F : Q W c m → (Fin m → ℂ) → ℂ) : Prop where
  hol : ∀ q, DifferentiableAt ℂ (F q) q.s
  bd : Poly fun q => F q q.s

namespace Good
variable {F G : Q W c m → (Fin m → ℂ) → ℂ}
theorem of {f : Q W c m → ℂ} (h : Poly f) : Good fun q _ => f q := ⟨fun _ => differentiableAt_const _, h⟩
theorem const (z : ℂ) : Good fun (_ : Q W c m) _ => z := of (.const z)
theorem mul (h : Good F) (k : Good G) : Good fun q s => F q s * G q s := ⟨fun q => (h.1 q).mul (k.1 q), h.2.mul k.2⟩
theorem add (h : Good F) (k : Good G) : Good fun q s => F q s + G q s := ⟨fun q => (h.1 q).add (k.1 q), h.2.add k.2⟩
theorem neg (h : Good F) : Good fun q s => -F q s := by simpa using h.mul (const (-1))
theorem sub (h : Good F) (k : Good G) : Good fun q s => F q s - G q s := h.add k.neg
theorem ite (h : Good F) (k : Good G) (P : Q W c m → Prop) [DecidablePred P] : Good fun q s => if P q then F q s else G q s :=
  ⟨fun q => by split_ifs; exacts [h.1 q, k.1 q], (h.2.norm.add k.2.norm).le fun q => by split_ifs <;> simp⟩
theorem prod {F : Fin m → Q W c m → (Fin m → ℂ) → ℂ} (h : ∀ a, Good (F a)) (u : Finset (Fin m)) : Good fun q s => ∏ a ∈ u, F a q s := by
  induction u using Finset.cons_induction with
  | empty => exact const 1
  | cons a u _ k => simpa only [Finset.prod_cons] using (h a).mul k
theorem coord (a) : Good fun (_ : Q W c m) s => s a := ⟨fun _ => by fun_prop, ((Poly.const c.y).add ((Poly.const 3).mul poly_H)).le fun q =>
  (norm_le_abs_re_add_abs_im _).trans (by rw [q.re, q.im, abs_of_pos q.pos]; exact add_le_add q.hi (q.le a))⟩
theorem inv (h : Good F) {g : Q W c m → ℝ} (k : Poly fun q => (g q)⁻¹) (pos : ∀ q, 0 < g q) (le : ∀ q, g q ≤ ‖F q q.s‖) : Good fun q s => (F q s)⁻¹ :=
  ⟨fun q => (h.1 q).inv (norm_pos_iff.1 ((pos q).trans_le (le q))), k.le fun q => (norm_inv _).trans_le (inv_anti₀ (pos q) (le q))⟩
theorem div (k : Good G) (h : Good F) (le : ∀ q : Q W c m, q.x ≤ |(F q q.s).re|) : Good fun q s => G q s / F q s :=
  k.mul (h.inv (g := (W.ι ·.i)) (Poly.size.le fun q => by
    rw [Real.norm_of_nonneg (inv_pos.2 (ι_pos q.two)).le, TowerWithFamilies.ι, one_div, inv_inv]; exact Real.log_le_self (Sized.pos q).le)
    (ι_pos ·.two) fun q => q.lo.trans ((le q).trans (abs_re_le_norm _)))
end Good

theorem chi_le (q : Q W c m) (a) {d : ℝ} (h : ∀ t, |t| ≤ 2 * W.H c q.i → d ≤ (q.t a - t) ^ 2) :
    ‖W.χ c q.i (q.s a)‖ ≤ ‖(Real.sqrt Real.pi : ℂ)⁻¹‖ * Real.exp 1 * 4 * W.H c q.i * Real.exp (-d) := by
  have H : 0 < W.H c q.i := Real.rpow_pos_of_pos (Sized.pos q) _
  refine (norm_mul_le_of_le le_rfl (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (1 + -d)) fun t k => ?_)).trans_eq ?_
  · rw [Set.uIoc_of_le (by linarith)] at k
    have := h t (abs_le.2 ⟨by linarith [k.1], k.2⟩)
    rw [norm_exp, Real.exp_le_exp]; simp [sq]; nlinarith [q.pos, q.hi.trans (y_le c).2]
  · rw [abs_of_pos (by linarith), Real.exp_add]; ring

theorem good_chi (a) : Good fun (q : Q W c m) s => W.χ c q.i (s a) := by
  refine ⟨fun q => ?_, (((Poly.const _).mul poly_H).mul (.const _)).le fun q => chi_le q a fun _ _ => sq_nonneg _⟩
  obtain ⟨g, h⟩ := Differentiable.isExactOn_univ (f := fun z : ℂ => exp (z ^ 2)) (by fun_prop)
  have d : Differentiable ℂ g := fun z => (h z trivial).differentiableAt
  have e (s : ℂ) (a b : ℝ) : ∫ t in a..b, exp ((s - t * I) ^ 2) = g (s - b * I) * I - g (s - a * I) * I :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => g (s - t * I) * I) (fun t _ =>
      (((h _ trivial).comp (t : ℂ) ((hasDerivAt_mul_const I).const_sub s)).mul_const I).comp_ofReal.congr_deriv (by simp [mul_assoc]))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [TowerWithFamilies.χ, e]; fun_prop

variable (W c) in
def IsHolomorphicPolyBounded : Prop := ∃ K E : ℝ, ∀ π π', B.rank π ≤ c.R → B.rank π' ≤ c.R → ∀ z : ℂ, |z.re| ≤ 2 * c.y →
  DifferentiableAt ℂ (W.DD π π') z ∧ ‖W.DD π π' z‖ ≤ K * (B.cond π * B.cond π' * (2 + ‖z‖)) ^ E

variable {c' : Consts} (A : W.A4 c') (le : c.R ≤ c'.R) {π ρ : Q W c m → B.Form} {F : Q W c m → (Fin m → ℂ) → ℂ}
include A

theorem pool_star {i π} (h : W.Pool c i π) : W.Pool c i (B.star π) := by rwa [TowerWithFamilies.Pool, (A.star π).2.1, (A.star π).2.2.1]

theorem poly_cond (h : ∀ q, W.Pool c q.i (π q)) : Poly fun q => B.cond (π q) :=
  poly_H.le fun q => (Real.norm_of_nonneg (zero_le_one.trans (A.rank _).2)).trans_le (h q).2

theorem one_le (π ρ) {x} (h : 1 ≤ x) : 1 ≤ B.cond π * B.cond ρ * x :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (A.rank π).2 (A.rank ρ).2) h

open scoped Classical

theorem polyBounded_pairSeries (D : IsHolomorphicPolyBounded W c) (a : ∀ q, W.Pool c q.i (π q)) (b : ∀ q, W.Pool c q.i (ρ q)) (h : Good F) (re : ∀ q, |(F q q.s).re| = 2 * q.x) :
    Good fun q s => W.DL (π q) (ρ q) (F q s) := by
  obtain ⟨K, E, D⟩ := D
  have k (q : Q W c m) := D _ _ (a q).1 (b q).1 _ ((re q).trans_le (by linarith [q.hi]))
  have g : Good fun q s => W.DD (π q) (ρ q) (F q s) := ⟨fun q => (k q).1.comp _ (h.1 q), ((Poly.const K).mul
    ((((poly_cond A a).mul (poly_cond A b)).mul ((Poly.const 2).add h.2.norm)).rpow (fun q => one_le A _ _ (one_le_two.trans (by simp))) E)).le fun q => (k q).2⟩
  exact ((g.mul (h.add (.const 1))).div h fun q => by linarith [re q, q.pos]).ite g _

include le

theorem good_inv (D : IsHolomorphicPolyBounded W c) (a : ∀ q, W.Pool c q.i (π q)) (b : ∀ q, W.Pool c q.i (ρ q)) (h : Good F) (re : ∀ q, (F q q.s).re = 0) :
    (Good fun q s => (W.DD (π q) (ρ q) (F q s))⁻¹) ∧ Good fun q s => (W.DL (π q) (ρ q) (F q s))⁻¹ := by
  obtain ⟨_, _, D⟩ := D
  obtain ⟨K, K0, br⟩ := A.brumleyBound₂
  have o (q) := one_le A (π q) (ρ q) (x := 1 + |(F q q.s).im|) (by simp)
  have pos (q) := mul_pos K0 (Real.rpow_pos_of_pos (one_pos.trans_le (o q)) (-c'.C))
  have br (q) := br _ _ ((a q).1.trans le) ((b q).1.trans le) (F q q.s).im
  simp only [fun q => show (F q q.s).im * I = F q q.s by simp [Complex.ext_iff, re]] at br
  have g : Good fun q s => (W.DD (π q) (ρ q) (F q s))⁻¹ := by
    refine ⟨fun q => ((D _ _ (a q).1 (b q).1 _ (by simp [re, (y_le c).1.le])).1.comp _ (h.1 q)).inv (norm_pos_iff.1 ((pos q).trans_le (br q))),
      .le ?_ fun q => (norm_inv _).trans_le (inv_anti₀ (pos q) (br q))⟩
    simp only [mul_inv, ← Real.rpow_neg (zero_le_one.trans (o _))]
    exact (Poly.const _).mul (.rpow (((poly_cond A a).mul (poly_cond A b)).mul ((Poly.const 1).add (h.2.norm.le fun q => by simp [abs_im_le_norm]))) o _)
  refine ⟨g, ?_⟩
  simp only [TowerWithFamilies.DL, apply_ite Inv.inv, inv_div, ← div_div]
  exact ((h.mul g).div (h.add (.const 1)) fun q => by simp [re]; linarith [q.hi, (y_le c).2]).ite g _

theorem polyBounded_pairFactor (D : IsHolomorphicPolyBounded W c) (a b) : Good fun (q : Q W c m) s => W.pf 0 (q.π a, s a) (q.π b, s b) := by
  have i (a b : Fin m) := (good_inv A le D (·.pool a) (·.pool b) (((Good.const 0).add (.coord a)).sub (.coord b)) (by simp)).2
  refine (((polyBounded_pairSeries A D (fun q => pool_star A (q.pool a)) (·.pool b) (((Good.const 0).sub (.coord a)).sub (.coord b)) fun q => ?_).mul
    (polyBounded_pairSeries A D (·.pool a) (fun q => pool_star A (q.pool b)) (((Good.const 0).add (.coord a)).add (.coord b)) fun q => ?_)).mul (i a b)).mul (i b a)
  all_goals have := q.pos; simp; clear * - this; grind

end ArtinSoluble.X.Fr.CommonShift
