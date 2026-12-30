import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.NumericalDimension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.LatticeVolumes

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open Robustness Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Robustness.Bridge hiding Limit Plain Whole
open scoped ENNReal
open Set (infinite_of_injective_forall_mem)
open scoped Polynomial

theorem natDegree_le {p : ℝ[X]} {m : ℕ} {C : ℝ} (h : ∀ T ≥ 1, |p.eval T| ≤ C * T ^ m) : p.natDegree ≤ m := Polynomial.natDegree_le_of_degree_le <| not_lt.1 fun k =>
  let ⟨T, big, one⟩ := (((p.abs_div_tendsto_atTop_atTop_of_degree_gt (.X ^ m) (by simpa using k) (by simp)).eventually_gt_atTop C).and (eventually_ge_atTop 1)).exists
  big.not_ge (by rw [Polynomial.eval_pow, Polynomial.eval_X, abs_div, abs_of_pos (a := T ^ m) (by positivity), div_le_iff₀ (by positivity)]; exact h T one)

theorem exists_monomial {C : ℝ} : ∀ {e : ℕ} {p : ℝ[X]}, (∀ t > 0, |p.eval t| ≤ C * t ^ e) → ∀ t, p.eval t = t ^ e * p.eval 1
  | 0, p, h, t => by rw [p.eq_C_of_natDegree_le_zero (natDegree_le fun T l => h T (by positivity))]; simp
  | e + 1, p, h, t => by
    obtain ⟨q, rfl⟩ : .X ∣ p := Polynomial.X_dvd_iff.2 (p.coeff_zero_eq_eval_zero.trans (abs_nonpos_iff.1 (le_of_tendsto_of_tendsto (b := 𝓝[>] 0)
      p.continuous.abs.continuousWithinAt (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (f := fun t : ℝ => C * t ^ (e + 1)) (by fun_prop) 0 0 (by simp)))
      (eventually_nhdsWithin_of_forall h))))
    have := exists_monomial (C := C) (e := e) (p := q) (fun t z => le_of_mul_le_mul_left (by simpa [abs_of_pos z, pow_succ', mul_left_comm] using h t z) z) t
    simp [this, pow_succ', mul_assoc]

variable {P : Type} [Divisors P] {d m e k : ℕ} [NeZero d] (X : Model P d) {H : (convex P).Convex} {a b r Z : Deg H}

theorem exists_polynomial (c : Cvx a) (k : Cvx b) : ∃ p : ℝ[X], ∀ t ≥ (0 : ℝ), X.vol ↑(a + t • b) = p.eval t := by
  have this {b : Deg H} (k : Cvx b) : ∃ p : ℝ[X], ∀ N : ℕ, X.vol ↑(a + (N : ℝ) • b) = p.eval (N : ℝ) :=
    (PolyFun.exists_line (Free.sheaf X.self one_pos H).hilbert a b).imp fun p eq N => by
      have cv := c.add (k.smul N.cast_nonneg)
      rw [← eq, ← Nat.cast_smul_eq_nsmul ℝ, ((Free.sheaf X.self one_pos H).hilbert_eq cv).trans (Free.dim_module (Y := X.self) (pos := one_pos) cv)]; simp
  obtain ⟨p, nat⟩ := this k
  have rat (j) {n : ℕ} (z : 0 < n) : X.vol ↑(a + ((j : ℕ) / n : ℝ) • b) = p.eval (j / n : ℝ) := by
    obtain ⟨q, e⟩ := this (k.smul (inv_nonneg.2 n.cast_nonneg))
    have same : p = q.comp (.X * .C (n : ℝ)) := Polynomial.eq_of_infinite_eval_eq _ _ (infinite_of_injective_forall_mem Nat.cast_injective fun N =>
      (nat N).symm.trans (by simpa [smul_smul, z.ne'] using e (N * n)))
    simpa [same, z.ne', smul_smul, div_eq_mul_inv] using e j
  have mono {s t : ℝ} (z : 0 ≤ s) (l : s ≤ t) : X.vol ↑(a + s • b) ≤ X.vol ↑(a + t • b) := Robustness.Covers.vol_le X (c.add (k.smul z)) (k.smul (sub_nonneg.2 l)).congr
  refine ⟨p, fun t z => le_antisymm (ge_of_tendsto ((p.continuous.tendsto t).comp ((tendsto_nat_ceil_mul_div_atTop z).comp tendsto_natCast_atTop_atTop)) ?_)
    (le_of_tendsto ((p.continuous.tendsto t).comp ((tendsto_nat_floor_mul_div_atTop z).comp tendsto_natCast_atTop_atTop)) ?_)⟩ <;> filter_upwards [eventually_gt_atTop 0] with n p
  exacts [(mono z ((le_div_iff₀ (by positivity)).2 (Nat.le_ceil _))).trans (rat _ p).le,
    (rat _ p).ge.trans (mono (by positivity) ((div_le_iff₀ (by positivity)).2 (Nat.floor_le (by positivity))))]

variable {X}

theorem Order.exists_generic (o : Order X m Z) (c : Cvx Z) : ∃ (G : Deg H → ℝ) (w : ℕ → ℝ), ∀ ⦃a : Deg H⦄, Cvx a →
    Tendsto (fun N : ℝ => X.vol ↑(a + N • Z) / N ^ m) atTop (𝓝 (G a)) ∧ ∀ T ≥ (0 : ℝ), G a * T ^ m = ∑ i ∈ .range (m + 1), X.vol ↑(a + (T * i) • Z) * w i := by
  choose! p eq using fun (a : Deg H) (k : Cvx a) => exists_polynomial X k c
  refine ⟨(p · |>.coeff m), fun i => (Lagrange.basis (.range (m + 1)) (Nat.cast (R := ℝ)) i).coeff m, fun a k => ?_⟩
  obtain ⟨C, le⟩ := o k
  have deg := natDegree_le (p := p a) fun T one => by
    rw [← eq a k T (by positivity), abs_of_nonneg (Free.vol_nonneg X (k.add (c.smul (by positivity))))]; exact le T one
  refine ⟨.congr' ((eventually_gt_atTop 0).mono fun N z => ?_) (((((p a).reflect m).continuous.tendsto' 0 _ (by simp [← Polynomial.coeff_zero_eq_eval_zero])).comp
    tendsto_inv_atTop_zero)), fun T z => ?_⟩
  · have := invertibleOfNonzero z.ne'
    exact (eq_div_iff (by positivity)).2 (.trans (by simpa using Polynomial.eval₂_reflect_mul_pow (.id ℝ) N m _ deg) (eq a k N z.le).symm)
  have := congr(Polynomial.coeff $(Lagrange.eq_interpolate (s := .range (m + 1)) (v := Nat.cast (R := ℝ)) (f := (p a).comp (.C T * .X)) Nat.cast_injective.injOn
    (Polynomial.degree_le_natDegree.trans_lt (mod_cast (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul deg (show _ ≤ 1 by compute_degree))).trans_lt (by simp)))) m)
  simp only [Polynomial.comp_C_mul_X_coeff, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at this
  exact this.trans (Finset.sum_congr rfl fun i _ => by rw [eq a k _ (by positivity)]; simp)

set_option maxHeartbeats 800000 in
theorem exists_volume (dim : e + k + m = d) (cZ : Cvx Z) (cr : Cvx r) (ca : Cvx a) (base : Order X m Z) (one : Order X (e + m) ↑(a + Z)) (two : Order X (k + m) ↑(r + Z)) :
    ∃ v, ∀ t ≥ (0 : ℝ), ∀ b > (0 : ℝ), ∀ x > (0 : ℝ), ∀ n : ℝ,
      Tendsto (fun N : ℝ => X.vol ↑(t • a + b • r + (x * N + n) • Z) / N ^ m) atTop (𝓝 (x ^ m * (b ^ k * (t ^ e * v)))) := by
  obtain ⟨G, w, h⟩ := base.exists_generic cZ
  have scale {a : Deg H} (c : Cvx a) {t : ℝ} (z : 0 < t) : G (t • a) = t ^ (e + k) * G a := mul_right_cancel₀ (pow_pos z m).ne' <| by
    rw [(h (c.smul z.le)).2 t z.le, mul_right_comm, ← pow_add, dim, show G a = _ by simpa only [one_pow, mul_one] using (h c).2 1 zero_le_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← X.vol_smul (c.add (cZ.smul (by positivity))) z.le]; congr 2; push_cast; module
  have bound {a r : Deg H} {j} (ca : Cvx a) (cr : Cvx r) (o : Order X (j + m) ↑(a + Z)) : ∃ C, ∀ T ≥ (1 : ℝ), |G (r + T • a)| ≤ C * T ^ j := by
    obtain ⟨C, le⟩ := o cr
    refine ⟨C * (m + 1) ^ (j + m) * ∑ i ∈ .range (m + 1), |w i|, fun T one => le_of_mul_le_mul_right (a := T ^ m) ?_ (by positivity)⟩
    have c := cr.add (ca.smul (zero_le_one.trans one))
    rw [← abs_of_pos (a := T ^ m) (by positivity), ← abs_mul, (h c).2 T (by positivity), abs_of_pos (a := T ^ m) (by positivity)]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (g := fun i => C * ((m + 1) * T) ^ (j + m) * |w i|) fun i l => ?_).trans
      (le_of_eq (by rw [← Finset.mul_sum, mul_pow]; ring)))
    replace l : (i : ℝ) < m + 1 := mod_cast Finset.mem_range.1 l
    have c := c.add (cZ.smul (show 0 ≤ T * i by positivity))
    rw [abs_mul, abs_of_nonneg (Free.vol_nonneg X c)]
    exact mul_le_mul_of_nonneg_right ((Robustness.Covers.vol_le X (b := r + ((m + 1) * T) • (a + Z)) c ((ca.smul (show 0 ≤ m * T by positivity)).add
      (cZ.smul (mul_nonneg (sub_nonneg.2 l.le) (zero_le_one.trans one)))).congr).trans (le _ (one_le_mul_of_one_le_of_one_le (by simp) one))) (abs_nonneg _)
  obtain ⟨p, eq⟩ : ∃ p : ℝ[X], ∀ t ≥ (0 : ℝ), G (r + t • a) = p.eval t := by
    choose p eq using fun i : ℕ => exists_polynomial X (cr.add (cZ.smul i.cast_nonneg)) ca
    exact ⟨∑ i ∈ .range (m + 1), p i * .C (w i), fun t z => by
      simpa only [one_pow, mul_one, one_mul, add_right_comm r (t • a), eq _ t z, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
        using (h (cr.add (ca.smul z))).2 1 zero_le_one⟩
  obtain ⟨⟨C, high⟩, C', low⟩ := And.intro (bound ca cr one) (bound cr ca two)
  have key := exists_monomial (C := max C C') (e := e) (p := p) fun t z => by
    rw [← eq t z.le]
    obtain l | l := le_total 1 t
    · exact (high t l).trans (by gcongr; exact le_max_left ..)
    rw [show r + t • a = t • (a + t⁻¹ • r) by rw [smul_add, smul_inv_smul₀ z.ne', add_comm], scale (ca.add (cr.smul (by positivity))) z, abs_mul, abs_of_pos (by positivity)]
    grw [low _ ((one_le_inv₀ z).2 l), ← le_max_right C C']
    exact le_of_eq (by rw [pow_add, inv_pow]; field_simp)
  refine ⟨p.eval 1, fun t z b b0 x x0 n => ?_⟩
  have c := cr.add (ca.smul (div_nonneg z b0.le))
  have top := tendsto_atTop_add_const_right _ n (tendsto_id.const_mul_atTop x0)
  have lim := (h (c.smul b0.le)).1.comp top
  rw [scale c b0, eq _ (div_nonneg z b0.le), key, smul_add, smul_smul, mul_div_cancel₀ _ b0.ne', add_comm (b • r)] at lim
  refine .congr' (((top.eventually_gt_atTop 0).and (eventually_gt_atTop 0)).mono fun N ⟨(p : 0 < x * N + n), q⟩ => ?_)
    ((((((tendsto_const_nhds (x := n)).div_atTop tendsto_id).const_add x).pow m).mul lim).trans_eq (congrArg 𝓝 (by rw [add_zero, pow_add, div_pow]; field_simp)))
  simp only [Function.comp, id, add_div' _ _ _ q.ne', div_pow]; field_simp

theorem eventually_sections_eq_bot [NeZero m] (dim : e + k + m = d) (cZ : Cvx Z) (cr : Cvx r) (ca : Cvx a) (base : Order X m Z) (one : Order X (e + m) ↑(a + Z))
    (two : Order X (k + m) ↑(r + Z)) (big : ∃ v > 0, ∀ᶠ N : ℝ in atTop, v ≤ X.vol ↑(a + r + N • Z) / N ^ m) {b x : ℝ} (neg : b < 0 ∧ k ≠ 0 ∨ x < 0) :
    ∀ᶠ N : ℝ in atTop, X.self.secs ↑(a + b • r + (x * N) • Z) = ⊥ := by
  obtain ⟨v, lim⟩ := exists_volume dim cZ cr ca base one two
  have pos : 0 < v := let ⟨_, z, l⟩ := big; z.trans_le (ge_of_tendsto (by simpa only [one_pow, one_mul, one_smul, add_zero] using lim 1 zero_le_one 1 one_pos 1 one_pos 0) l)
  obtain ⟨β, ξ, β0, ξ0, β1, ξ1, zero⟩ : ∃ β ξ : ℝ, 0 < β ∧ 0 < ξ ∧ 0 ≤ β + b ∧ 0 ≤ ξ + x ∧ (β + b = 0 ∧ k ≠ 0 ∨ ξ + x = 0) := by
    obtain l | l := neg
    exacts [⟨-b, |x| + 1, by grind⟩, ⟨|b| + 1, -x, by grind⟩]
  obtain ⟨δ, z, lt⟩ := ((Continuous.tendsto' (f := fun δ : ℝ => (ξ + x + δ) ^ m * ((β + b + δ) ^ k * (2 ^ e * v))) (by fun_prop) 0 0
    (by obtain e | e := zero <;> simp [e, NeZero.ne m])).eventually_lt_const (show 0 < ξ ^ m * (β ^ k * (1 ^ e * v)) by positivity)).exists_gt
  filter_upwards [(lim 2 zero_le_two _ (add_pos_of_nonneg_of_pos β1 z) _ (add_pos_of_nonneg_of_pos ξ1 z) 0).eventually_lt
    (lim 1 zero_le_one _ (add_pos β0 z) _ (add_pos ξ0 z) 0) (lt.trans_le (by gcongr <;> linarith)), eventually_gt_atTop 0] with N lt N0
  refine eq_bot_iff.2 ?_
  rintro _ ⟨s, rfl | ⟨V, _, near, l, -⟩, rfl⟩; · simp
  exact (lt.not_ge (div_le_div_of_nonneg_right (Effective.vol_le ((Effective.of_convex near.1).mono (l.trans_eq (by push_cast; module)))
    (((ca.smul zero_le_one).add (cr.smul (by positivity))).add (cZ.smul (by positivity)))
    (((ca.smul zero_le_two).add (cr.smul (by positivity))).add (cZ.smul (by positivity)))) (by positivity))).elim

end FormsAsCovers.Summit.Far.Halves
