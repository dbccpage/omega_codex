import Gln.GaussianModel.FiniteCovers.InfinitePlace.Defs
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.DifferenceEquationFactor
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

noncomputable section
namespace FiniteCoverTheory.Forms
open Filter Topology Complex
open Polynomial hiding mirror
open Automorphic.Standard (mirror differentiable_mirror)
open scoped ComplexConjugate

variable {f g A B : ℂ → ℂ} {P Q : ℂ[X]}

structure Entire (f : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ f
  ne : ∃ s, f s ≠ 0

namespace Entire
variable (h : Entire f)
include h

theorem cancel (d : Differentiable ℂ g) (e : ∀ s, f s * g s = 0) (s) : g s = 0 :=
  have ⟨z, n⟩ := h.ne
  (AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (U := .univ) (fun z _ => h.differentiable.analyticAt z) (fun z _ => d.analyticAt z)
    (fun z _ => e z) isPreconnected_univ).resolve_left (fun k => n (k z trivial)) s trivial

theorem mul (k : Entire g) : Entire (f * g) :=
  ⟨h.1.mul k.1, not_forall.1 fun e => k.ne.elim fun s n => n (h.cancel k.1 e s)⟩

theorem shift : Entire fun s => f (s - 2) := ⟨h.1.comp (by fun_prop), h.ne.elim fun s n => ⟨s + 2, by simpa⟩⟩

theorem mirror : Entire (mirror f) :=
  ⟨differentiable_mirror h.1, h.ne.elim fun s n => ⟨1 - conj s, by simpa [Automorphic.Standard.mirror]⟩⟩

end Entire

theorem eq_of_tail (d : Differentiable ℂ f) (d' : Differentiable ℂ g) (e : ∀ᶠ x : ℝ in atTop, f x = g x) : f = g := by
  obtain ⟨a, e⟩ := eventually_atTop.1 e
  refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := (a : ℂ)) (fun z _ => d.analyticAt z) (fun z _ => d'.analyticAt z) ?_
  have t : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] a) (𝓝[≠] (a : ℂ)) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x m => by simpa using m.out.ne'
  exact t.frequently (eventually_nhdsWithin_of_forall (s := .Ioi a) fun x m => e x (le_of_lt m)).frequently

def recurrenceFilter : Filter ℕ := comap (fun n => (fun c : ℝ => Circle.exp c) ^ n) (𝓝 1) ⊓ atTop

instance : recurrenceFilter.NeBot := neBot_inf_comap_iff_map'.2 (mapClusterPt_one_atTop_pow fun c : ℝ => Circle.exp c)

structure IsRecurrentEntire (A : ℂ → ℂ) : Prop extends Entire A where
  tendsto (s) : Tendsto (fun n : ℕ => A (s + n * I)) recurrenceFilter (𝓝 (A s))

theorem IsRecurrentEntire.mul (h : IsRecurrentEntire A) (k : IsRecurrentEntire B) : IsRecurrentEntire (A * B) := ⟨h.1.mul k.1, fun s => (h.2 s).mul (k.2 s)⟩

theorem IsRecurrentEntire.shift (h : IsRecurrentEntire A) : IsRecurrentEntire fun s => A (s - 2) := ⟨h.1.shift, fun s => by simpa only [add_sub_right_comm] using h.2 (s - 2)⟩

theorem IsRecurrentEntire.mirror (h : IsRecurrentEntire A) : IsRecurrentEntire (mirror A) :=
  ⟨h.1.mirror, fun s => (h.2 (1 - conj s)).star.congr fun n => by simp [Automorphic.Standard.mirror, ← sub_sub]⟩

theorem isRecurrentEntire_const {c : ℂ} (n : c ≠ 0) : IsRecurrentEntire fun _ => c := ⟨⟨differentiable_const c, 0, n⟩, fun _ => tendsto_const_nhds⟩

theorem isRecurrentEntire_exp (c : ℝ) : IsRecurrentEntire fun s => exp (c * s) := by
  refine ⟨⟨by fun_prop, 0, exp_ne_zero _⟩, fun s => ?_⟩
  have t : Tendsto (fun n : ℕ => ((Circle.exp c ^ n : Circle) : ℂ)) recurrenceFilter (𝓝 1) :=
    ((continuous_subtype_val.comp (continuous_apply (A := fun _ : ℝ => Circle) c)).tendsto 1).comp (tendsto_comap.mono_left inf_le_left)
  refine (mul_one (exp (c * s)) ▸ t.const_mul (exp (c * s))).congr fun n => ?_
  rw [Circle.coe_pow, Circle.coe_exp, ← exp_nat_mul, ← exp_add]; ring_nf

theorem isRecurrentEntire_cpow {q : ℝ} (p : 0 < q) : IsRecurrentEntire fun s => (q : ℂ) ^ s := by
  simpa only [cpow_def_of_ne_zero (ofReal_ne_zero.2 p.ne'), ofReal_log p.le] using isRecurrentEntire_exp q.log

theorem eventually_factor_ne (p : Nat.Primes) (d : Differentiable ℂ f) (n : f 0 ≠ 0) : ∀ᶠ x : ℝ in atTop, f ((p : ℂ) ^ (-(x : ℂ))) ≠ 0 := by
  refine (d.continuous.tendsto 0 |>.comp (tendsto_zero_iff_norm_tendsto_zero.2 ?_)).eventually_ne n
  simp only [norm_natCast_cpow_of_pos p.2.pos, neg_re, ofReal_re]
  exact (tendsto_rpow_atBot_of_base_gt_one _ (mod_cast p.2.one_lt)).comp tendsto_neg_atTop_atBot

theorem recurs_factor (p : Nat.Primes) (d : Differentiable ℂ f) (n : f 0 ≠ 0) : IsRecurrentEntire fun s => f ((p : ℂ) ^ (-s)) := by
  have h : IsRecurrentEntire fun s : ℂ => (p : ℂ) ^ (-s) := by
    simpa [cpow_def_of_ne_zero (Nat.cast_ne_zero.2 p.2.ne_zero)] using isRecurrentEntire_exp (-Real.log p)
  exact ⟨⟨d.comp h.1.1, _, (eventually_factor_ne p d n).exists.choose_spec⟩, fun s => (d.continuous.tendsto _).comp (h.2 s)⟩

theorem tendsto_coeff {n : ℕ} (l : P.natDegree ≤ n) : Tendsto (fun z => P.eval z / z ^ n) (Bornology.cobounded ℂ) (𝓝 (P.coeff n)) := by
  have t := ((reflect n P).continuous.tendsto 0).comp (tendsto_inv₀_cobounded (α := ℂ))
  rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero] at t
  refine t.congr' ((Bornology.eventually_ne_cobounded 0).mono fun z ne => ?_)
  let := invertibleOfNonzero ne
  exact eq_div_of_mul_eq (pow_ne_zero n ne) (by simpa using eval₂_reflect_mul_pow (.id ℂ) z n P l)

theorem IsRecurrentEntire.coeff (a : IsRecurrentEntire A) (b : IsRecurrentEntire B) (e : ∀ s, P.eval s * A s = Q.eval s * B s) {n : ℕ} (p : P.natDegree ≤ n)
    (q : Q.natDegree ≤ n) (s) : P.coeff n * A s = Q.coeff n * B s := by
  have t : Tendsto (fun n : ℕ => s + n * I) recurrenceFilter (Bornology.cobounded ℂ) :=
    ((tendsto_const_add_cobounded s).comp (tendsto_norm_atTop_iff_cobounded.1 (by simpa using tendsto_natCast_atTop_atTop))).mono_left inf_le_right
  refine tendsto_nhds_unique (((tendsto_coeff p).comp t).mul (a.2 s)) ((((tendsto_coeff q).comp t).mul (b.2 s)).congr fun k => ?_)
  simp only [Function.comp, div_mul_eq_mul_div, e]

theorem IsRecurrentEntire.eq (a : IsRecurrentEntire A) (b : IsRecurrentEntire B) (p : P.Monic) (q : Q.Monic) (e : ∀ s, P.eval s * A s = Q.eval s * B s) : P = Q := by
  wlog l : Q.natDegree ≤ P.natDegree generalizing A B P Q
  · exact (this b a q p (fun s => (e s).symm) (le_of_not_ge l)).symm
  have h := a.coeff b e le_rfl l
  simp only [p.coeff_natDegree, one_mul] at h
  have k : C (Q.coeff P.natDegree) * P = Q := Polynomial.funext fun s => sub_eq_zero.1 <|
    b.cancel (g := fun s => (C (Q.coeff P.natDegree) * P).eval s - Q.eval s) ((Polynomial.differentiable _).sub Q.differentiable)
      (fun s => by rw [eval_C_mul]; linear_combination e s - P.eval s * h s) s
  have one : Q.coeff P.natDegree = 1 := by simpa [p.leadingCoeff, q.leadingCoeff] using congrArg leadingCoeff k
  simpa [one] using k

structure Steps (f : ℂ → ℂ) (P : ℂ[X]) : Prop extends Entire f where
  monic : P.Monic
  out : ∃ A B, IsRecurrentEntire A ∧ IsRecurrentEntire B ∧ ∀ s, f (s - 2) * mirror f s * A s = P.eval s * B s * (f s * mirror f (s - 2))

theorem IsRecurrentEntire.steps (h : IsRecurrentEntire A) : Steps A 1 :=
  ⟨h.1, monic_one, _, _, h.mul h.mirror.shift, h.shift.mul h.mirror, fun s => by simp⟩

theorem Steps.of_const (h : Entire f) (m : P.Monic) {c : ℂ} (n : c ≠ 0)
    (e : ∀ s, f (s - 2) * mirror f s * c = P.eval s * (f s * mirror f (s - 2))) : Steps f P :=
  ⟨h, m, _, _, isRecurrentEntire_const n, isRecurrentEntire_const one_ne_zero, by simpa using e⟩

theorem Steps.mul (h : Steps f P) (k : Steps g Q) : Steps (f * g) (P * Q) := by
  obtain ⟨A, B, a, b, e⟩ := h.out
  obtain ⟨A', B', a', b', e'⟩ := k.out
  refine ⟨h.1.mul k.1, h.monic.mul k.monic, _, _, a.mul a', b.mul b', fun s => ?_⟩
  simp only [mirror, Pi.mul_apply, map_mul, eval_mul] at *
  linear_combination congr($(e s) * $(e' s))

theorem steps_prod {ι : Type} (μ : Multiset ι) {f : ι → ℂ → ℂ} {P : ι → ℂ[X]} (h : ∀ i, Steps (f i) (P i)) :
    Steps (fun s => (μ.map (f · s)).prod) (μ.map P).prod := by
  induction μ using Multiset.induction with
  | empty => exact (isRecurrentEntire_const one_ne_zero).steps
  | cons i μ ih => simpa only [Multiset.map_cons, Multiset.prod_cons] using! (h i).mul ih

theorem Steps.unique (h : Steps f P) (k : Steps f Q) : P = Q := by
  obtain ⟨A, B, a, b, e⟩ := h.out
  obtain ⟨A', B', a', b', e'⟩ := k.out
  refine (b.mul a').eq (b'.mul a) h.monic k.monic fun s => sub_eq_zero.1 <| (h.1.mul h.1.mirror.shift).cancel
    ((P.differentiable.mul (b.mul a').1.1).sub (Q.differentiable.mul (b'.mul a).1.1)) (fun s => ?_) s
  simp only [Pi.mul_apply, Pi.sub_apply]
  linear_combination A s * e' s - A' s * e s

def gammaPoly (m : ℂ) : ℂ[X] := (X - C (2 - m)) * (X - C (1 + conj m))

theorem steps_gamma (m : ℂ) : Steps (fun s => (Gammaℝ (s + m))⁻¹) (gammaPoly m) := by
  have pi : (Real.pi : ℂ) ≠ 0 := by simp
  have h (s) : (Gammaℝ s)⁻¹ = s / (2 * Real.pi) * (Gammaℝ (s + 2))⁻¹ := by
    obtain rfl | n := eq_or_ne s 0
    · simp [Gammaℝ_def]
    · rw [Gammaℝ_add_two n]; field_simp
  refine .of_const ⟨differentiable_Gammaℝ_inv.comp (by fun_prop), 1 - m, by simp⟩ ((monic_X_sub_C _).mul (monic_X_sub_C _))
    (c := -(2 * Real.pi) ^ 2) (by simp) fun s => ?_
  simp only [mirror, gammaPoly, eval_mul, eval_sub, eval_X, eval_C]
  rw [h (s - 2 + m), h (1 - conj s + m), show s - 2 + m + 2 = s + m by ring,
    show 1 - conj s + m + 2 = 1 - conj (s - 2) + m by simp [map_ofNat]; ring]
  generalize (Gammaℝ (s + m))⁻¹ = x, (Gammaℝ (1 - conj (s - 2) + m))⁻¹ = y
  simp only [map_mul, map_div₀, map_add, map_sub, map_one, conj_conj, map_ofNat, conj_ofReal]
  field_simp; ring

def ratios : Submonoid (ℂ → ℂ) where
  carrier := {g | ∃ u v, Steps u 1 ∧ Steps v 1 ∧ ∀ᶠ x : ℝ in atTop, g x * v x = u x}
  one_mem' := ⟨_, _, (isRecurrentEntire_const one_ne_zero).steps, (isRecurrentEntire_const one_ne_zero).steps, by simp⟩
  mul_mem' := fun ⟨u, v, a, b, e⟩ ⟨u', v', a', b', e'⟩ => ⟨u * u', v * v', mul_one (1 : ℂ[X]) ▸ a.mul a', mul_one (1 : ℂ[X]) ▸ b.mul b', by
    filter_upwards [e, e'] with x e e'; simp only [Pi.mul_apply, ← e, ← e']; ring⟩

theorem Steps.ratio (h : Steps f 1) : f ∈ ratios := ⟨_, _, h, (isRecurrentEntire_const one_ne_zero).steps, by simp⟩

theorem factor_mem (p : Nat.Primes) (d : Differentiable ℂ f) (n : f 0 ≠ 0) (k : ℤ) : (fun s => f ((p : ℂ) ^ (-s)) ^ k) ∈ ratios := by
  have h := (recurs_factor p d n).steps
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact pow_mem h.ratio k
  have : (fun s => (f ((p : ℂ) ^ (-s)))⁻¹) ∈ ratios :=
    ⟨_, _, (isRecurrentEntire_const one_ne_zero).steps, h, (eventually_factor_ne p d n).mono fun _ => inv_mul_cancel₀⟩
  simpa [Pi.pow_def] using pow_mem this k

theorem prod_mem_ratios {ι : Type} (μ : Multiset ι) {f : ι → ℂ → ℂ} (h : ∀ i, f i ∈ ratios) : (fun s => (μ.map (f · s)).prod) ∈ ratios := by
  induction μ using Multiset.induction with
  | empty => exact ratios.one_mem
  | cons i μ ih => simpa only [Multiset.map_cons, Multiset.prod_cons] using! mul_mem (h i) ih

theorem Steps.eq_gamma {α μ} (h : Steps f P) (c : Completion α μ) {D : Nat.Primes → ℂ → ℂ} (d : ∀ p, Differentiable ℂ (D p))
    (n : ∀ p, D p 0 ≠ 0) (e : ∀ᶠ p in cofinite, ∀ x, ((α p).map (1 - · * x)).prod = D p x)
    (prod : ∀ᶠ x : ℝ in atTop, HasProd (fun p : Nat.Primes => (D p ((p : ℂ) ^ (-(x : ℂ))))⁻¹) (f x)) : P = (μ.map gammaPoly).prod := by
  classical
  obtain ⟨T, e⟩ : ∃ T : Finset Nat.Primes, ∀ p ∉ T, ∀ x, ((α p).map (1 - · * x)).prod = D p x := ⟨(eventually_cofinite.1 e).toFinset, by simp⟩
  let E p (x : ℂ) := ((α p).map (1 - · * x)).prod
  have d' p : Differentiable ℂ (E p) := by
    unfold E; induction α p using Multiset.induction with
    | empty => simp
    | cons _ _ ih => simpa using! Differentiable.mul (by fun_prop) ih
  have n' p : E p 0 ≠ 0 := by simp [E]
  have η : c.η ≠ 0 := norm_ne_zero_iff.1 (c.norm_η ▸ one_ne_zero)
  have Ξ : Steps c.Ξ 1 := .of_const ⟨c.entire, 0, fun z => by simpa using c.riemann _ z⟩ monic_one one_ne_zero fun s => by
    rw [c.equation s, c.equation (s - 2), mirror, mirror, eval_one]; ring
  have pole (τ : ℝ) : (fun s : ℂ => (s - τ * I) * (s - τ * I - 1)) ∈ ratios :=
    Steps.ratio <| .of_const ⟨by fun_prop, 2 + τ * I, by norm_num⟩ monic_one one_ne_zero fun s => by simp [mirror, map_ofNat]; ring
  obtain ⟨u, v, a, b, k⟩ := mul_mem (mul_mem (mul_mem (prod_mem_ratios c.poles pole) (isRecurrentEntire_cpow c.Q_pos).steps.ratio)
    (prod_mem_ratios c.extra fun e => factor_mem (f := fun x => 1 - e.2.1 * x) e.1 (by fun_prop) (by simp) e.2.2))
    (prod_mem_ratios T.1 fun p => mul_mem (factor_mem p (d p) (n p) 1) (factor_mem p (d' p) (n' p) (-1)))
  have left := (Ξ.mul (steps_prod μ steps_gamma)).mul b
  rw [eq_of_tail left.1.1 (a.mul h).1.1] at left
  · simpa using (a.mul h).unique left
  have far : ∀ᶠ x : ℝ in atTop, ∀ m ∈ μ.toFinset, Gammaℝ (x + m) ≠ 0 := μ.toFinset.eventually_all.2 fun m _ =>
    (eventually_gt_atTop (-m.re)).mono fun x l => Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  filter_upwards [k, prod, far, eventually_gt_atTop 1, T.eventually_all.2 fun p _ => eventually_factor_ne p (d p) (n p)] with x k prod far l ne
  obtain ⟨y, prod', eq⟩ := c.hasProd x l
  have t := prod.mul (hasProd_subtype_iff_mulIndicator.1 (T.hasProd fun p => D p ((p : ℂ) ^ (-(x : ℂ))) * (E p ((p : ℂ) ^ (-(x : ℂ))))⁻¹))
  have : y = _ := prod'.unique <| t.congr_fun fun p => by
    by_cases m : p ∈ T
    · simp [m, ne p m, E]
    · simp [m, e p m]
  have G : (μ.map fun m => Gammaℝ (x + m)).prod ≠ 0 := by simpa using far
  simp only [Pi.mul_apply, ← k, eq, this, zpow_one, zpow_neg, Multiset.prod_map_inv, Finset.prod_map_val]
  generalize (c.poles.map fun τ : ℝ => (x - τ * I) * (x - τ * I - 1)).prod = z
  field_simp

end FiniteCoverTheory.Forms
