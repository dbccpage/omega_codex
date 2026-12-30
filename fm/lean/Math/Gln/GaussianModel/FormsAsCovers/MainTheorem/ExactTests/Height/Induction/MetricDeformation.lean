import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Induction.SmoothPaths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.ChernClass.Main

noncomputable section
namespace FormsAsCovers.Summit.Height.Step
open Filter TensorProduct Scope
open Real (exp log sigmoid exp_pos)
open Grand.Limit (Divisors)
open PowerSeries (coeff)
open MvPolynomial (aeval)
variable {P I ι : Type} [Divisors P] [Fintype ι] {S : Scope P I} {f g u v w : I → P → ℝ} {M N : Matrix ι ι S.C} {x η n : S.A} {θ : I → ℝ} {j : ℕ}

variable (S) in
abbrev ex (f : I → P → ℝ) := re S fun i p => exp (f i p)

def state (M N : Matrix ι ι S.C) (w u v : I → P → ℝ) : Monad S.C ι :=
  ⟨ex S (fun i p => -soft (u i p)) • M, ex S (fun i p => -gain (w i p) (v i p)) • N, re S fun i p => u i p - soft (u i p)⟩
abbrev left (x : S.A) (u : I → P → ℝ) := x + S.greens.a (re S fun i p => soft (u i p))
abbrev right (η : S.A) (w v : I → P → ℝ) := η + S.greens.a (re S fun i p => gain (w i p) (v i p))
def value (M N : Matrix ι ι S.C) (x η n : S.A) (w u v : I → P → ℝ) := (state M N w u v).chern S.greens.a (left x u) (right η w v) n

structure Rays (M N : Matrix ι ι S.C) (x η : S.A) : Prop where
  left : S.greens.IsRay M x
  right : S.greens.IsRay N η
  agree : S.greens.Agree M N
  star : M.IsHermitian ∧ N.IsHermitian

variable (S) in
abbrev up := S.lift (Prod.fst : I × unitInterval → I)

def Holo (M N : Matrix ι ι S.C) (x η : S.A) : Prop := Rays M N x η ∧ Rays (M.map (up S).C) (N.map (up S).C) ((up S).A x) ((up S).A η)

structure Ready (M N : Matrix ι ι S.C) (x η n : S.A) (w u v : I → P → ℝ) (θ : I → ℝ) : Prop where
  hu : u ∈ S.reals
  hv : v ∈ S.reals
  hw : w ∈ S.reals
  neg : w ≤ 0
  le : w ≤ v
  log : S.HasLog fun i p => (1 - exp (w i p) : ℝ)
  left : M.trace = 1
  right : N.trace = 1 - ex S w
  shell : ∃ t ∈ S.coords, S.co t = (M * N).trace ∧ S.Tiny fun i p => t i p - exp (u i p + v i p)
  α : ∃ d ∈ moderate P S.l, S.cl d = S.greens.a (re S u) + x - n ∧ ∀ i p, 0 < S.z p → d i p ≠ 0 → u i p ≤ -S.l i
  β : ∃ d ∈ moderate P S.l, S.cl d = S.greens.a (re S v) + η + n ∧ ∀ i p, 0 < S.z p → d i p ≠ 0 → v i p + θ i ≤ -S.l i

theorem soft_nonneg (u) : 0 ≤ soft u := Real.log_nonneg (by simp [Real.exp_nonneg])
theorem le_soft (u) : u ≤ soft u := Real.exp_le_exp.1 (by simp [exp_soft])
theorem gain_nonneg {w v} (le : w ≤ v) : 0 ≤ gain w v := Real.log_nonneg (one_le le)
theorem le_gain {w v} (neg : w ≤ 0) (le : w ≤ v) : v ≤ gain w v := Real.exp_le_exp.1 (by simpa [exp_gain le])
theorem reals_soft (h : u ∈ S.reals) : (fun i p => soft (u i p)) ∈ S.reals := reals_comp h temperate_softplus

theorem eventually_up {q : I × P → Prop} (h : ∀ᶠ x in S.filter, q x) : ∀ᶠ x in S.timed.filter, q (x.1.1, x.2) :=
  Scope.eventually_iff.2 ((Scope.eventually_iff.1 h).mono fun _ h i => h i.1)

theorem up_re (h : f ∈ S.reals) : (up S).C (re S f) = re S.timed (f ·.1) := (up S).co (coords_real h)

def Goes (s : S.timed.C) (a b : S.C) (c d : S.timed.C) : Prop := (a, b, .inl c + .inr (s * d)) ∈ S.paths

namespace Goes
variable {s c d c' d' : S.timed.C} {a b a' b' : S.C}

theorem const (a) : Goes s a a ((up S).C a) 0 := by
  obtain ⟨⟨f, m⟩, rfl⟩ := hom_surjective a
  simpa only [Goes, hom_eq, (up S).co m, map_zero, mul_zero] using (isPath_const m).mem

theorem add (x : Goes s a b c d) (y : Goes s a' b' c' d') : Goes s (a + a') (b + b') (c + c') (d + d') := by
  convert add_mem x y using 0; simp only [Goes, Prod.mk_add_mk]; congr! 3; ext <;> simp; ring

theorem mul (x : Goes s a b c d) (y : Goes s a' b' c' d') : Goes s (a * a') (b * b') (c * c') (c * d' + c' * d) := by
  convert mul_mem x y using 0; simp only [Goes, Prod.mk_mul_mk]; congr! 3; ext <;> simp; ring

theorem all {m₀ m₁ : Monad S.C ι} {m : Monad S.timed.C ι} (h : ∀ o, Goes s (m₀.eval (.X o)) (m₁.eval (.X o)) (m.eval (.X o)) (m.eval (Monad.flow (.X o)))) (f) :
    Goes s (m₀.eval f) (m₁.eval f) (m.eval f) (m.eval (Monad.flow f)) := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa only [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap, map_zero] using const (s := s) (algebraMap ℂ _ c)
  | add f g a b => simpa only [map_add] using a.add b
  | mul_X f o a => simpa only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] using a.mul (h o)

theorem flows (x : Goes s a b c d) {r} (h : ∀ f, S.timed.greens.a (s * f) = r * S.timed.greens.a f) (y) :
    (y + S.greens.a a, y + S.greens.a b, .inl ((up S).A y + S.timed.greens.a c) + .inr (r * S.timed.greens.a d)) ∈ S.flows := by
  simpa [add_assoc, h] using add_mem (flows_const y) (flows_a x)

end Goes

theorem eq_of_tangent {σ : Type} {a b : σ → S.A} {f d c} {Φ : MvPolynomial σ ℂ} (z : tangent f d Φ = 0) (mem : ∀ i, (a i, b i, .inl (f i) + .inr (c * d i)) ∈ S.flows) : aeval a Φ = aeval b Φ := by
  refine eq_of_flows (x := (aeval a Φ, aeval b Φ, aeval (fun i => (.inl (f i) + .inr (c * d i) : DualNumber S.timed.A)) Φ)) ?_ ((tangent_eq f (c * d ·) Φ subset_rfl).trans ?_)
  · clear z
    induction Φ using MvPolynomial.induction_on with
    | C r => simp only [MvPolynomial.aeval_C]; exact S.flows.algebraMap_mem r
    | add _ _ x y => simp only [map_add]; exact add_mem x y
    | mul_X _ i x => simp only [map_mul, MvPolynomial.aeval_X]; simpa only [Prod.mk_mul_mk] using S.flows.mul_mem x (mem i)
  simp only [mul_assoc, ← Finset.mul_sum, ← tangent_eq f d Φ subset_rfl, z, mul_zero]

namespace Ready
variable (h : Ready M N x η n w u v θ)
include h

theorem a_eq : (state M N w u v).a = ex S fun i p => u i p - soft (u i p) := by
  rw [Monad.a, state, Matrix.trace_smul, h.left, smul_eq_mul, mul_one, ← re_one, ← map_sub]; congr; ext i p
  simp [Real.exp_sub, Real.exp_neg, exp_soft]; field_simp; ring

theorem trace_eq : (state M N w u v).B.trace = re S fun i p => exp (-gain (w i p) (v i p)) * (1 - exp (w i p)) := by
  rw [state, Matrix.trace_smul, h.right, ← re_one, ← map_sub]
  exact (re_mul (reals_exp (neg_mem (reals_gain h.hv h.hw h.neg h.le)) fun i p => neg_nonpos.2 (gain_nonneg (h.le i p))) (sub_mem (one_mem _) (reals_exp h.hw h.neg))).symm

theorem b_eq : (state M N w u v).b = ex S fun i p => v i p - gain (w i p) (v i p) := by
  rw [Monad.b, h.trace_eq, ← re_one, ← map_sub]; congr; ext i p
  have := one_le (h.le i p)
  simp [Real.exp_sub, Real.exp_neg, exp_gain (h.le i p)]; field_simp; ring

theorem holds (r : Rays M N x η) (pos : 0 ≤ θ) : letI m := state M N w u v; m.Holds S.greens (Step.left x u) (Step.right η w v) n ∧ S.greens.Decides {m.a, 1 - m.a, m.b, 1 - m.b} := by
  have su := reals_soft h.hu; have gv := reals_gain h.hv h.hw h.neg h.le
  have e₁ := reals_exp (neg_mem su) fun i p => neg_nonpos.2 (soft_nonneg _); have e₂ := reals_exp (neg_mem gv) fun i p => neg_nonpos.2 (gain_nonneg (h.le i p))
  have ea := reals_exp (sub_mem h.hu su) fun i p => sub_nonpos.2 (le_soft _); have eb := reals_exp (sub_mem h.hv gv) fun i p => sub_nonpos.2 (le_gain (h.neg i p) (h.le i p))
  have less i p : exp (-gain (w i p) (v i p)) ≤ 1 := by simpa using gain_nonneg (h.le i p)
  obtain ⟨⟨d, md, ed, off⟩, ⟨d', md', ed', off'⟩, t, mt, et, tiny⟩ := And.intro h.α (And.intro h.β h.shell)
  have α := null_off md ea (.of_forall fun x p q => by simp; linarith [off _ _ p q, soft_nonneg (u x.1 x.2)])
  have β := null_off md' eb (.of_forall fun x p q => by simp; linarith [off' _ _ p q, gain_nonneg (h.le x.1 x.2), show 0 ≤ θ x.1 from pos _])
  refine ⟨⟨ray_smul r.left (by convert! (isExp (neg_mem su) e₁).2 using 1; rw [← map_neg]; exact congrArg (S.greens.flat _ ∘ S.greens.a) (neg_eq_iff_eq_neg.1 (map_neg (re S) _).symm)),
    ray_smul r.right (by convert! (isExp (neg_mem gv) e₂).2 using 1; rw [← map_neg]; exact congrArg (S.greens.flat _ ∘ S.greens.a) (neg_eq_iff_eq_neg.1 (map_neg (re S) _).symm)), agree_smul r.agree _ _, ?_,
    h.a_eq ▸ flat_congr (c := -S.greens.a (re S (u - _))) (isExp (sub_mem h.hu su) ea).2 (by convert! α using 2; rw [ed, map_sub, map_sub]; ring),
    h.b_eq ▸ flat_congr (c := -S.greens.a (re S (v - _))) (isExp (sub_mem h.hv gv) eb).2 (by convert! β using 2; rw [ed', map_sub, map_sub]; ring),
    h.a_eq ▸ (isExp (sub_mem h.hu su) ea).1, by rw [h.a_eq]; convert! α using 2; rw [ed, show (state M N w u v).l = _ from map_sub (re S) u _, map_sub]; ring⟩, decides (Set.toFinite _) ?_⟩
  · rw [h.a_eq, h.b_eq, state, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, ← et]
    refine (congrArg (· * _) (re_mul e₁ e₂).symm).trans (((co_mul (coords_real (mul_mem e₁ e₂)) mt).symm.trans (sub_eq_zero.1 ((map_sub ..).symm.trans ?_))).trans (re_mul ea eb))
    refine (co_eq_zero (sub_mem (mul_mem (coords_real (mul_mem e₁ e₂)) mt) (coords_real (mul_mem ea eb)))).2 (tiny_mono tiny (.of_forall fun ⟨i, p⟩ _ => ?_))
    dsimp; rw [← Real.exp_add, ← Real.exp_add, show u i p - soft (u i p) + (v i p - gain (w i p) (v i p)) = -soft (u i p) + -gain (w i p) (v i p) + (u i p + v i p) by ring,
      Real.exp_add _ (u i p + _), Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simp; linarith [soft_nonneg (u i p), gain_nonneg (h.le i p)])
  have self {f} (m : f ∈ S.reals) (e : (fun i p => exp (f i p)) ∈ S.reals) : ∃ g ∈ S.coords, S.HasLog g ∧ S.co g = ex S f :=
    ⟨_, coords_real e, ⟨f, m, 0, fun _ => .of_forall fun _ _ => by simp; positivity⟩, rfl⟩
  rintro _ (rfl | rfl | rfl | rfl)
  · exact h.a_eq ▸ self (sub_mem h.hu su) ea
  · simpa only [Monad.a, sub_sub_cancel, state, Matrix.trace_smul, h.left, smul_eq_mul, mul_one] using! self (neg_mem su) e₁
  · exact h.b_eq ▸ self (sub_mem h.hv gv) eb
  obtain ⟨d, m, k, near⟩ := h.log
  refine ⟨_, coords_real (mul_mem e₂ (sub_mem (one_mem _) (reals_exp h.hw h.neg))), ⟨_, add_mem (neg_mem gv) m, k, fun j => (near j).mono fun ⟨i, p⟩ near z => ?_⟩,
    h.trace_eq.symm.trans (sub_sub_cancel ..).symm⟩
  have pe := exp_pos (-gain (w i p) (v i p))
  have := mul_le_of_le_one_left (show 0 ≤ 1 / (S.l i + 2 : ℝ) ^ j by positivity) (less i p)
  simp only [Complex.norm_real, Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.one_apply, norm_mul, Real.exp_add, Real.norm_of_nonneg pe.le] at near ⊢
  exact (near z).imp (by linarith [mul_le_mul_of_nonneg_left · pe.le]) (by linarith [mul_le_mul_of_nonneg_left · pe.le])

theorem timed (slow : Slow S.l θ) (pos : 0 ≤ θ) : Ready (M.map (up S).C) (N.map (up S).C) ((up S).A x) ((up S).A η) ((up S).A n + S.timed.greens.a (re S.timed fun x _ => -(θ x.1 * x.2)))
    (w ·.1) (fun x p => u x.1 p - θ x.1 * x.2) (fun x p => v x.1 p + θ x.1 * x.2) 0 := by
  have time : (fun x _ => θ x.1 * x.2) ∈ S.timed.reals := (mul_mem (smooth_const (reals_slow slow)) smooth_time).choose_spec.1.1.1
  have range (x : I × unitInterval) : 0 ≤ θ x.1 * x.2 ∧ θ x.1 * x.2 ≤ θ x.1 := ⟨mul_nonneg (pos _) x.2.2.1, mul_le_of_le_one_right (pos _) x.2.2.2⟩
  obtain ⟨⟨d, md, ed, off⟩, ⟨d', md', ed', off'⟩, t, mt, et, tiny⟩ := And.intro h.α (And.intro h.β h.shell)
  refine ⟨sub_mem (reals_comap h.hu _) time, add_mem (reals_comap h.hv _) time, reals_comap h.hw _, (h.neg ·.1), fun x p => le_add_of_le_of_nonneg (h.le _ p) (range x).1,
    let ⟨_, m, k, near⟩ := h.log; ⟨_, reals_comap m _, k, fun j => eventually_up (near j)⟩, by rw [← AddMonoidHom.map_trace, h.left, map_one],
    by rw [← AddMonoidHom.map_trace, h.right, map_sub, map_one, up_re (reals_exp h.hw h.neg)],
    ⟨(t ·.1), ⟨reals_comap mt.1 _, reals_comap mt.2 _⟩, by rw [← (up S).co mt, et, AddMonoidHom.map_trace, Matrix.map_mul], fun k => by simpa only [sub_add_add_cancel] using eventually_up (tiny k)⟩,
    ⟨_, moderate_comp md _, ?_, fun x p z q => (sub_le_self _ (range x).1).trans (off _ p z q)⟩, ⟨_, moderate_comp md' _, ?_, fun x p z q => by dsimp; linarith [off' _ p z q, range x]⟩⟩
  · rw [← (up S).cl md, ed, map_sub, map_add, (up S).a, up_re h.hu, show (re S.timed fun x p => u x.1 p - θ x.1 * x.2) = _ from map_add (re S.timed) (u ·.1) fun x _ => -(θ x.1 * x.2), map_add]; ring
  · rw [← (up S).cl md', ed', map_add, map_add, (up S).a, up_re h.hv, show re S.timed (v ·.1) = _ from
      .trans (congrArg _ (by ext; simp)) (map_add (re S.timed) (fun x p => v x.1 p + θ x.1 * x.2) fun x _ => -(θ x.1 * x.2)), map_add]; ring

set_option maxHeartbeats 800000 in
theorem slide (r : Holo M N x η) (slow : Slow S.l θ) (pos : 0 ≤ θ) (le : Fintype.card ι ≤ j) : coeff j (value M N x η n w u v) =
    coeff j (value M N x η (n + S.greens.a (re S fun i _ => -θ i)) w (fun i p => u i p - θ i) fun i p => v i p + θ i) := by
  have k := h.timed slow pos
  obtain ⟨holds, dec⟩ := k.holds r.2 le_rfl
  have time := mul_mem (smooth_const (reals_slow slow)) smooth_time
  have mu := sub_mem (smooth_const h.hu) time
  have su := smooth_comp (φ := soft) mu temperate_softplus; have gv := smooth_gain (add_mem (smooth_const h.hv) time) h.hw h.neg k.le
  have e₁ := smooth_exp (neg_mem su) fun _ _ => neg_nonpos.2 (soft_nonneg _); have e₂ := smooth_exp (neg_mem gv) fun x p => neg_nonpos.2 (gain_nonneg (k.le x p))
  have zero := holds.tangent_eq_zero (r.2.star.1.smul (star_re e₁.choose_spec.1.1.1)) (r.2.star.2.smul (star_re e₂.choose_spec.1.1.1)) dec le
  have ea := k.a_eq; have eb := k.b_eq
  set m := state (M.map (up S).C) _ _ _ _
  let s := re S.timed fun x _ => -θ x.1
  have goes {f g} (mf : f ∈ smooth S) (mg : g ∈ S.timed.reals) (d : ∀ (x : I × unitInterval) p, HasDerivAt (fun t => f (x.1, t) p) (-θ x.1 * g x p) x.2) :
      Goes s (re S fun i p => f (i, 0) p) (re S fun i p => f (i, 1) p) (re S.timed fun x p => f (x.1, x.2) p) (re S.timed g) := by
    dsimp only [Goes, s]; rw [← re_mul (f := fun x _ => -θ x.1) (reals_comap (neg_mem (reals_slow slow)) _) mg]; exact (smooth_path mf d).mem
  have dt (x : I × unitInterval) : HasDerivAt (θ x.1 * ·) (θ x.1) x.2 := hasDerivAt_const_mul _
  have ds (x : I × unitInterval) p : HasDerivAt (fun t => soft (u x.1 p - θ x.1 * t)) (-θ x.1 * exp (u x.1 p - θ x.1 * x.2 - soft (u x.1 p - θ x.1 * x.2))) x.2 :=
    ((((dt x).const_sub _).exp.const_add 1).log (by positivity)).congr_deriv (by rw [Real.exp_sub _ (soft _), exp_soft]; ring)
  have dg (x : I × unitInterval) p : HasDerivAt (fun t => gain (w x.1 p) (v x.1 p + θ x.1 * t)) (-θ x.1 * -exp (v x.1 p + θ x.1 * x.2 - gain (w x.1 p) (v x.1 p + θ x.1 * x.2))) x.2 :=
    ((((dt x).const_add _).exp.const_add _).log (one_pos.trans_le (one_le (k.le x p))).ne').congr_deriv (by rw [Real.exp_sub, exp_gain (k.le x p)]; ring)
  have ra := reals_exp (sub_mem k.hu (reals_soft k.hu)) fun i p => sub_nonpos.2 (le_soft _)
  have rb := reals_exp (sub_mem k.hv (reals_gain k.hv k.hw k.neg k.le)) fun i p => sub_nonpos.2 (le_gain (k.neg i p) (k.le i p))
  let m₁ := state M N w (fun i p => u i p - θ i) fun i p => v i p + θ i
  have gen (o) : Goes s ((state M N w u v).eval (.X o)) (m₁.eval (.X o)) (m.eval (.X o)) (m.eval (Monad.flow (.X o))) := by
    have fa : m.eval Monad.free.a = m.a := by simp [Monad.a, Monad.eval, Monad.free, Matrix.trace]
    have fb : m.eval Monad.free.b = m.b := by simp [Monad.b, Monad.eval, Monad.free, Matrix.trace]
    rw [Monad.flow, MvPolynomial.mkDerivation_X]
    obtain _ | ⟨_ | _, i, j⟩ := o <;> simp only [Option.elim, cond, map_sub, map_mul, map_neg, map_one, fa, fb, ea, eb] <;> simp only [Monad.eval, MvPolynomial.aeval_X, Option.elim, cond]
    · convert goes (sub_mem mu su) (sub_mem (one_mem _) ra) fun x p => (((dt x).const_sub (u x.1 p)).sub (ds x p)).congr_deriv (by dsimp; ring) using 1
      exacts [by simp [state], by simp [m₁, state], rfl, by rw [map_sub, re_one]; rfl]
    · convert Goes.mul (goes e₁ (neg_mem (mul_mem ra e₁.choose_spec.1.1.1)) fun x p => (ds x p).neg.exp.congr_deriv (by dsimp; ring)) (.const (M i j)) using 1
      exacts [by simp [state], by simp [m₁, state], rfl, by rw [map_neg, re_mul ra e₁.choose_spec.1.1.1]; dsimp [m, state, ex]; ring]
    · convert Goes.mul (goes e₂ (mul_mem rb e₂.choose_spec.1.1.1) fun x p => (dg x p).neg.exp.congr_deriv (by dsimp; ring)) (.const (N i j)) using 1
      exacts [by simp [state], by simp [m₁, state], rfl, by rw [re_mul rb e₂.choose_spec.1.1.1]; dsimp [m, state, ex]; ring]
  have speed := a_scalar (S := S.timed) (c := fun x : I × unitInterval => -θ x.1) (slow.imp fun _ h x => by simpa using h x.1)
  rw [value, value, ← Monad.aeval_poly, ← Monad.aeval_poly]
  refine eq_of_tangent (c := S.timed.scalar fun x => -θ x.1) zero (Sum.rec (fun f => by simpa using (Goes.all gen f).flows speed 0) fun i => ?_)
  fin_cases i
  · simpa [ea] using (goes su ra ds).flows speed x
  · simpa [eb] using (goes gv (neg_mem rb) dg).flows speed η
  · simpa [re_one, show (re S fun _ _ => 0) = 0 from map_zero _] using (goes (neg_mem time) (one_mem _) fun x _ => (dt x).neg.congr_deriv (mul_one _).symm).flows speed n

end Ready
end FormsAsCovers.Summit.Height.Step
