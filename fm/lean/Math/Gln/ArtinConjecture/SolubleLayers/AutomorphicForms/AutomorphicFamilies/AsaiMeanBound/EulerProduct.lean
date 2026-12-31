import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.AsaiMeanBound.RandomEulerProduct
import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.InductionStep
noncomputable section
open Filter Topology MeasureTheory Real ArtinGalois.AW ArtinGalois.AW.Places
open scoped ComplexConjugate
namespace ArtinSoluble.X.Fr.AsaiMeanBound
open scoped Classical
variable {B : Base} {τ : B.P → ℂ} {N s : ℝ}

def lq (v : B.V) : ℝ := if B.split v then log (B.q v) else log (B.q v) / 2
def p1 (v : B.V) : B.P := ⟨(v, false, 1), by simp⟩
@[simp] theorem place_primeAbove (v : B.V) : pl (p1 v) = v := rfl
@[simp] theorem deg_p1 (v : B.V) : deg (p1 v) = 1 := rfl
@[simp] theorem place_conj (p : B.P) : pl (bar p) = pl p := by
  by_cases h : B.split (pl p)
  exacts [(congrArg pl (dif_pos h : bar p = _)).trans rfl, congrArg pl (dif_neg h)]
@[simp] theorem deg_bar (p : B.P) : deg (bar p) = deg p := by
  by_cases h : B.split (pl p)
  exacts [(congrArg deg (dif_pos h : bar p = _)).trans rfl, congrArg deg (dif_neg h)]
def side (p : B.P) : Bool := p.1.2.1
theorem side_split {p : B.P} : side p = true → B.split (pl p) := p.2
@[simp] theorem side_p1 (v : B.V) : side (p1 v) = false := rfl
theorem side_bar (p : B.P) : side (bar p) = if B.split (pl p) then !side p else side p := by
  split_ifs with h
  exacts [congrArg side (dif_pos h), congrArg side (dif_neg h)]
theorem p_ext {p q : B.P} : p = q ↔ pl p = pl q ∧ side p = side q ∧ deg p = deg q :=
  ⟨fun h => by simp [h], fun ⟨a, b, c⟩ => Subtype.ext (Prod.ext a (Prod.ext b (PNat.eq c)))⟩
theorem bar_invol : Function.Involutive (bar : B.P → _) := fun p => p_ext.2 (by by_cases h : B.split (pl p) <;> simp [side_bar, h])

theorem lq_ge (A : B.toPlaces.HasBoundedNormMultiplicity) (v : B.V) : 1 / 3 ≤ lq v := by
  have : log 2 ≤ log (B.q v) := log_le_log two_pos (mod_cast A.1 v)
  unfold lq; split_ifs <;> linarith [log_two_gt_d9]

def dom (s : ℝ) (p : B.P) : ℝ := exp 1 * (tt s (lq (pl p)) * exp (deg p * (-1 / 3)))

theorem summable_dom (H : Mertens (lq (B := B))) (h : 0 < s) : Summable (dom (B := B) s) := by
  have g : Summable fun x : Bool × ℕ+ => exp ((x.2 : ℕ) * (-1 / 3)) := (summable_prod_of_nonneg fun _ => (exp_pos _).le).2
    ⟨fun _ => ((summable_exp_nat_mul_iff (a := -1 / 3)).2 (by norm_num)).comp_injective PNat.coe_injective, .of_finite⟩
  exact (((H.summable s h).mul_of_nonneg g (fun _ => (tt_pos ..).le) fun _ => (exp_pos _).le).mul_left (exp 1)).comp_injective
    (i := fun p : B.P => p.1) Subtype.val_injective

variable (τ) in
def f1 (p : B.P) (u : ℂ) : ℂ := mu p * τ p / deg p * Complex.exp (-(1 + 2 * u) * (deg p * lq (pl p) : ℝ))
variable (τ) in
def f2 (p : B.P) (u : ℂ) : ℂ := τ p * τ (bar p) / deg p * Complex.exp (-(1 + 2 * u) * (deg p * log (B.q (pl p)) : ℝ))
variable (τ) in
def logEulerProduct (u : ℂ) : ℂ := ∑' p, (f2 τ p u / 2 - f1 τ p u)
variable (τ) in
def lead (v : B.V) : ℝ := if B.split v then ‖τ (p1 v)‖ ^ 2 else -(τ (p1 v)).re

theorem lead_le (b : ∀ p, ‖τ p‖ ≤ N) (v) : |lead τ v| ≤ N * N + N := by
  have := b (p1 v); have := norm_nonneg (τ (p1 v))
  unfold lead; split_ifs
  · rw [abs_sq]; nlinarith
  · grw [abs_neg, Complex.abs_re_le_norm]; nlinarith

variable (A : B.toPlaces.HasBoundedNormMultiplicity) (H : Mertens (lq (B := B)))
include A

theorem f_le (b : ∀ p, ‖τ p‖ ≤ N) {u : ℂ} (u0 : 0 ≤ u.re) (p) (h : s ≤ 2 * u.re ∨ s = 1 ∧ deg p ≠ 1) :
    ‖f2 τ p u / 2‖ ≤ N * N * dom s p ∧ ‖f1 τ p u‖ ≤ N * dom s p := by
  have d1 : 1 ≤ deg p := p.1.2.2.2
  have d : (1 : ℝ) ≤ deg p := mod_cast d1
  have l := lq_ge A (pl p)
  have e (y) (k : lq (pl p) ≤ y) : ‖Complex.exp (-(1 + 2 * u) * (deg p * y : ℝ))‖ ≤ dom s p := by
    rw [Complex.norm_exp, Complex.re_mul_ofReal, dom, tt, ← exp_add, ← exp_add, exp_le_exp, show (-(1 + 2 * u)).re = -(1 + 2 * u.re) by simp, neg_mul]
    grw [← k]
    have z : 0 ≤ u.re * lq (pl p) := by positivity
    obtain h | ⟨rfl, h⟩ := h
    · nlinarith
    · have : (2 : ℝ) ≤ deg p := mod_cast (by omega : 2 ≤ deg p)
      nlinarith
  have dv (x : ℂ) : ‖x / deg p‖ ≤ ‖x‖ := by simpa using div_le_self (norm_nonneg x) d
  refine ⟨le_trans (b := ‖f2 τ p u‖) (by simp) (norm_mul_le_of_le ((dv _).trans (norm_mul_le_of_le (b _) (b _))) (e _ ?_)),
    norm_mul_le_of_le ((dv _).trans (.trans ?_ (b p))) (e _ le_rfl)⟩
  · unfold lq; split_ifs <;> linarith [log_natCast_nonneg (B.q (pl p))]
  · unfold mu; split_ifs <;> simp

include H

theorem logEulerProduct_analytic (b : ∀ p, ‖τ p‖ ≤ N) : AnalyticOnNhd ℂ (logEulerProduct τ) {u | 0 < u.re} := fun u (h : 0 < u.re) =>
  have o : IsOpen {z : ℂ | u.re < 2 * z.re} := isOpen_lt continuous_const (by fun_prop)
  (Complex.differentiableOn_tsum_of_summable_norm (F := fun p u => f2 τ p u / 2 - f1 τ p u)
    (((summable_dom H h).mul_left (N * N)).add ((summable_dom H h).mul_left N)) (fun p => by unfold f1 f2; fun_prop) o
    fun p z (k : u.re < _) => (f_le A b (by linarith) p (.inl k.le)).elim norm_sub_le_of_le).analyticAt (o.mem_nhds (lt_two_mul_self h))

theorem asaiSeries_eq_exp (b : ∀ p, ‖τ p‖ ≤ N) {u : ℂ} (h : 0 < u.re) :
    ArtinGalois.AsaiFamilyMasses.Apm (-1) (sh (fun p => τ p / (√(deg p * nm p) : ℝ)) u) = Complex.exp (logEulerProduct τ u) := by
  have l (p) := f_le A b h.le p (.inl (lt_two_mul_self h).le)
  have e (p) : sh (fun p => τ p / (√(deg p * nm p) : ℝ)) u p =
      τ p / (√(deg p) : ℝ) * Complex.exp (-(1 + 2 * u) * (deg p * (log (B.q (pl p)) / 2) : ℝ)) := by
    have n0 : (0 : ℝ) < nm p := Nat.cast_pos.2 (pow_pos (two_pos.trans_le (A.1 _)) _)
    rw [sh, sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, ← div_div, ← exp_log (sqrt_pos.2 n0), log_sqrt n0.le,
      Complex.cpow_def_of_ne_zero (mod_cast n0.ne'), ← Complex.natCast_log, Complex.ofReal_exp, mul_comm_div, ← Complex.exp_sub, nm, Nat.cast_pow, log_pow]
    congr 2; push_cast; ring
  have sq (n : ℕ) : ((√n : ℝ) * (√n : ℝ) : ℂ) = n := mod_cast mul_self_sqrt n.cast_nonneg
  rw [logEulerProduct, (((summable_dom H h).mul_left _).of_norm_bounded (l · |>.1)).tsum_sub (((summable_dom H h).mul_left _).of_norm_bounded (l · |>.2)),
    tsum_div_const, sub_eq_neg_add, ArtinGalois.AsaiFamilyMasses.Apm, pr, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
  refine congrArg₂ (fun x y => Complex.exp (-x + y / 2)) (tsum_congr fun p => ?_) (tsum_congr fun p => ?_)
  · by_cases k : B.split (pl p)
    · simp [f1, mu, k]
    · rw [e, f1, lq, if_neg k, ← sq (deg p)]; ring
  · rw [e, e, deg_bar, place_conj, mul_mul_mul_comm, div_mul_div_comm, sq, ← Complex.exp_add, f2]
    congr 2; push_cast; ring

theorem re_logEulerProduct_le (N : ℝ) : ∃ C, ∀ τ : B.P → ℂ, (∀ p, ‖τ p‖ ≤ N) → (∀ p, τ (bar p) = conj (τ p)) → ∀ s > 0,
    (logEulerProduct τ (s / 2 : ℝ)).re ≤ ∑' v, tt s (lq v) * lead τ v + C := by
  have D {s} (h : 0 < s) := ((summable_dom H h).mul_left (N * N)).add ((summable_dom H h).mul_left N)
  refine (D one_pos).imp fun C hC τ b cj s s0 => ?_
  have u0 : 0 ≤ ((s / 2 : ℝ) : ℂ).re := (half_pos s0).le
  obtain ⟨m, hm⟩ : Summable fun v => tt s (lq v) * lead τ v := ((H.1 s s0).norm.mul_right _).of_norm_bounded fun v => norm_mul_le_of_le le_rfl (lead_le b v)
  have h1 : HasSum (fun p : B.P => if p1 (pl p) = p then tt s (lq (pl p)) * lead τ (pl p) else 0) m :=
    ((Function.LeftInverse.injective place_primeAbove).hasSum_iff fun p h => if_neg fun e => h ⟨_, e⟩).1 (hm.congr_fun fun v => if_pos rfl)
  rw [hm.tsum_eq, ← add_self_div_two m]
  refine hasSum_le (fun p => ?_) (Complex.hasSum_re ((D s0).of_norm_bounded fun p =>
    (f_le A b u0 p (.inl (mul_div_cancel₀ s two_ne_zero).ge)).elim norm_sub_le_of_le).hasSum) (((h1.add ((bar_invol.toPerm _).hasSum_iff.2 h1)).div_const 2).add hC)
  simp only [Function.comp, Function.Involutive.coe_toPerm, place_conj]
  obtain d | d := ne_or_eq (deg p) 1
  · rw [if_neg (by simp [p_ext, d.symm]), if_neg (by simp [p_ext, d.symm]), add_zero, zero_div, zero_add]
    exact (Complex.re_le_norm _).trans ((f_le A b u0 p (.inr ⟨rfl, d⟩)).elim norm_sub_le_of_le)
  have N0 := (norm_nonneg _).trans (b p)
  have d0 : 0 ≤ dom 1 p := by unfold dom tt; positivity
  have ex (y : ℝ) : Complex.exp (-(1 + 2 * (s / 2 : ℝ)) * y) = tt s y := by rw [tt]; push_cast; congr 1; ring
  simp only [f1, f2, ex, d, Nat.cast_one, div_one, one_mul, cj, Complex.mul_conj', ← Complex.ofReal_pow, Complex.sub_re, Complex.div_ofNat_re,
    Complex.re_mul_ofReal, Complex.ofReal_re]
  by_cases k : B.split (pl p)
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    cases t : side p
    · have e : p1 (pl p) = p := by simp [p_ext, d, t]
      rw [if_pos e, if_neg (by simp [p_ext, side_bar, k, t])]; simp [mu, lq, lead, k, e, mul_comm]
    · have e : p1 (pl p) = bar p := by simp [p_ext, d, t, side_bar, k]
      rw [if_pos e, if_neg (by simp [p_ext, t])]; simp [mu, lq, lead, k, e, cj, mul_comm]
  · have e : p1 (pl p) = p := by simpa [p_ext, d] using mt side_split k
    have : ‖τ p‖ ^ 2 * tt s (log (B.q (pl p))) ≤ N ^ 2 * dom 1 p := by
      refine mul_le_mul (by grw [b p]) ?_ (tt_pos ..).le (sq_nonneg _)
      simp only [dom, tt, ← exp_add, exp_le_exp, lq, if_neg k, d, Nat.cast_one]; nlinarith [log_natCast_nonneg (B.q (pl p))]
    rw [show bar p = p from dif_neg k, if_pos e, lead, if_neg k, e, show mu p = 1 by simp [mu, k, d], one_mul]
    linarith [mul_nonneg N0 d0, mul_nonneg (sq_nonneg N) d0]

end ArtinSoluble.X.Fr.AsaiMeanBound
