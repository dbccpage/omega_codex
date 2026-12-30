import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Weierstrass
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.JacobiMontgomeryLadder
noncomputable section
open Filter Topology
open scoped Nat
namespace ArtinSoluble.L.Op.WeierstrassTaylor

section
open PowerSeries
variable {K : Type} [Field K] [CharZero K] {ι : ℂ →+* K} {f g : ℂ → ℂ} {F G : K⟦X⟧}

variable (ι) in
def tay (f : ℂ → ℂ) : K⟦X⟧ := .mk fun n => ι (iteratedDeriv n f 0) / n !

@[simp] theorem const_tay : constantCoeff (tay ι f) = ι (f 0) := by simp [tay]

theorem tay_deriv : tay ι (deriv f) = d⁄dX (tay ι f) := by
  ext n
  have := n.cast_add_one_ne_zero (R := K)
  simp [tay, coeff_derivative, iteratedDeriv_succ', Nat.factorial_succ]; field_simp

theorem tay_scale (c : ℂ) : tay ι (fun w => f (c * w)) = rescale (ι c) (tay ι f) := by
  have (n : ℕ) : iteratedDeriv n (fun w => f (c * w)) = fun w => c ^ n * iteratedDeriv n f (c * w) := by
    induction n with
    | zero => simp
    | succ n ih => simp [iteratedDeriv_succ, ih, deriv_comp_mul_left, pow_succ, mul_assoc]
  ext n; simp [tay, this, mul_div_assoc]

variable (ι) in
structure Tay (f : ℂ → ℂ) (F : K⟦X⟧) : Prop where
  an : AnalyticAt ℂ f 0
  eq : tay ι f = F

theorem Tay.const (c : ℂ) : Tay ι (fun _ => c) (C (ι c)) := ⟨analyticAt_const, by
  ext (_ | n) <;> simp [tay, iteratedDeriv_const]⟩

theorem Tay.add (h : Tay ι f F) (k : Tay ι g G) : Tay ι (fun w => f w + g w) (F + G) := ⟨h.an.add k.an, by
  ext n; simp [← h.eq, ← k.eq, tay, iteratedDeriv_fun_add h.an.contDiffAt k.an.contDiffAt, add_div]⟩

theorem Tay.mul (h : Tay ι f F) (k : Tay ι g G) : Tay ι (fun w => f w * g w) (F * G) := ⟨h.an.mul k.an, by
  ext n
  simp only [← h.eq, ← k.eq, tay, iteratedDeriv_fun_mul h.an.contDiffAt k.an.contDiffAt, coeff_mul, coeff_mk, map_sum, Finset.sum_div,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_mul, map_natCast]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : (n ! : K) ≠ 0 := mod_cast n.factorial_ne_zero
  rw [Nat.cast_choose K (Finset.mem_range_succ_iff.1 hi)]; field_simp⟩

theorem Tay.poly (h : Tay ι f F) (Q : Polynomial ℂ) : Tay ι (fun w => Q.eval (f w)) ((Q.map ι).aeval F) := by
  induction Q using Polynomial.induction_on with
  | C c => simpa using Tay.const c
  | add _ _ a b => simpa using a.add b
  | monomial n c a => simpa [pow_succ, mul_assoc] using a.mul h

theorem analyticAt_comp_const_mul {c z : ℂ} (h : AnalyticAt ℂ f (c * z)) : AnalyticAt ℂ (fun w => f (c * w)) z := h.comp (f := (c * ·)) (by fun_prop)

theorem Tay.scale (h : Tay ι f F) (c : ℂ) : Tay ι (fun w => f (c * w)) (rescale (ι c) F) :=
  ⟨analyticAt_comp_const_mul (by simpa using h.an), h.eq ▸ tay_scale c⟩

theorem Tay.iff (h : Tay ι f F) (k : Tay ι g G) : F = G ↔ f =ᶠ[𝓝[≠] 0] g := by
  rw [← h.eq, ← k.eq]
  refine ⟨fun e => .filter_mono ?_ nhdsWithin_le_nhds, fun e => ?_⟩
  · have (n : ℕ) : iteratedDeriv n f 0 = iteratedDeriv n g 0 := ι.injective (by
      simpa [tay, n.factorial_ne_zero] using congrArg (coeff n) e)
    have a := h.an.hasFPowerSeriesAt.sub k.an.hasFPowerSeriesAt
    simp only [this, sub_self] at a
    exact a.eventually_eq_zero.mono fun _ => sub_eq_zero.1
  · simp only [tay, EventuallyEq.iteratedDeriv_eq _ ((h.an.frequently_eq_iff_eventually_eq k.an).1 e.frequently)]

end

open Polynomial PeriodPair

structure IsMontgomeryCoord (L : PeriodPair) (x : ℂ → ℂ) (κ a : ℂ) : Prop where
  ne : κ ≠ 0
  ell : IsEll L x
  even : ∀ w, x (-w) = x w
  an : ∀ z, Reg x z → AnalyticAt ℂ x z
  pole : ∃ ω, Half L ω ∧ ∀ z, Reg x z ↔ z + ω ∉ L.lattice
  zero : ∀ z, Reg x z → (x z = 0 ↔ z ∈ L.lattice)
  surj : ∀ y, ∃ z, Reg x z ∧ x z = y
  ode : ∀ z, Reg x z → (κ * deriv x z) ^ 2 = 4 * x z * (1 + a * x z + x z ^ 2)
  rat : ∀ f, IsEll L f → ∃ A B Q : ℂ[X], Q ≠ 0 ∧ (∀ y, Q.eval y = 0 → ∃ z, Reg x z ∧ ¬ Reg f z ∧ x z = y) ∧
    Gen fun w => f w * Q.eval (x w) = A.eval (x w) + deriv x w * B.eval (x w)

variable {L : PeriodPair} {x : ℂ → ℂ} {ω κ a z : ℂ}

theorem Half.isMontgomeryCoord_of_ode (h : Half L ω) (ne : κ ≠ 0) (hx : ∀ z, x z = κ ^ 2 * (℘[L] (z + ω) - ℘[L] ω))
    (ode : ∀ z, z + ω ∉ L.lattice → κ ^ 6 * ℘'[L] (z + ω) ^ 2 = 4 * x z * (1 + a * x z + x z ^ 2)) : IsMontgomeryCoord L x κ a := by
  have ex := funext hx
  have wp (z) : (κ ^ 2)⁻¹ * x z + ℘[L] ω = ℘[L] (z + ω) := by simp [hx, ne]
  have an (z) (hz : z + ω ∉ L.lattice) : AnalyticAt ℂ x z := ex ▸
    analyticAt_const.mul (((L.analyticOnNhd_weierstrassP _ hz).comp (f := (· + ω)) (by fun_prop)).sub analyticAt_const)
  have r (z) : Reg x z ↔ z + ω ∉ L.lattice := ⟨fun k => reg_wp.1 (reg_shift.1
    (funext wp ▸ ((Reg.const (κ ^ 2)⁻¹).mul k).add (.const (℘[L] ω)))), fun k => reg (an z k)⟩
  have d (z) : _root_.deriv x z = κ ^ 2 * ℘'[L] (z + ω) := by simp [ex, deriv_comp_add_const]
  refine ⟨ne, ex ▸ (ell_const _).mul ((ell_wp.shift ω).sub (ell_const _)), by simp [hx, h.even], by simpa only [r], ⟨ω, h, r⟩,
    fun z k => ⟨fun e => ?_, fun e => ?_⟩, fun y => ?_, fun z k => ?_, fun f hf => ?_⟩
  · convert sub_mem (h.inj ((r z).1 k) (by simp [← wp, e])) h.two using 1; ring
  · simp [hx, add_comm z, L.weierstrassP_add_coe ω ⟨z, e⟩]
  · obtain ⟨z, hz, e⟩ := wp_surj L ((κ ^ 2)⁻¹ * y + ℘[L] ω)
    exact ⟨z - ω, by simpa [r], by simp [hx, e, ne]⟩
  · rw [← ode z ((r z).1 k), d]; ring
  · obtain ⟨Q, ⟨Q0, root⟩, k⟩ := (hf.shift (-ω)).exists_den
    obtain ⟨A, B, e⟩ := ((hf.shift (-ω)).mul (ell_wp.poly Q)).exists_poly k
    let T : ℂ[X] := C (κ ^ 2)⁻¹ * X + C (℘[L] ω)
    refine ⟨A.comp T, C (κ ^ 2)⁻¹ * B.comp T, Q.comp T, fun e => Q0 (Polynomial.funext fun y => ?_), fun y hy => ?_,
      (e.shift ω).mono fun w e => ?_⟩
    · have := congrArg (eval (κ ^ 2 * (y - ℘[L] ω))) e
      simpa [T, ne] using this
    · obtain ⟨z, hz, n, e⟩ := root _ (eval_comp.symm.trans hy)
      exact ⟨z + -ω, by simpa [r], mt reg_shift.2 n, by simp [hx, e, T, ne]⟩
    · simpa [T, wp, d, mul_mul_mul_comm (κ ^ 2), ne] using e

theorem exists_isMontgomeryCoord_norm_le_one {K : Type} [NormedField K] [IsUltrametricDist K] (ι : ℂ →+* K) (L : PeriodPair) :
    ∃ x κ a, IsMontgomeryCoord L x κ a ∧ ‖ι a‖ ≤ 1 := by
  obtain ⟨ω, b, c, h, hb, hc, n, sq⟩ : ∃ ω b c, Half L ω ∧ ℘[L] ω ≠ b ∧ ℘[L] ω ≠ c ∧ ‖ι (℘[L] ω - b)‖ = ‖ι (℘[L] ω - c)‖ ∧
      ∀ z ∉ L.lattice, ℘'[L] z ^ 2 = 4 * (℘[L] z - ℘[L] ω) * (℘[L] z - b) * (℘[L] z - c) := by
    obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc, sq⟩ := exists_halves L
    simp only [map_sub, ← dist_eq_norm]
    have (a b c : K) : dist a b = dist a c ∨ dist b a = dist b c ∨ dist c a = dist c b := by
      have := IsUltrametricDist.dist_eq_max_of_dist_ne_dist a b c
      rw [dist_comm b a, dist_comm c a, dist_comm c b]; grind
    obtain e | e | e := this (ι (℘[L] a)) (ι (℘[L] b)) (ι (℘[L] c))
    exacts [⟨a, _, _, ha, ab, ac, e, sq⟩, ⟨b, _, _, hb, ab.symm, bc, e, fun z h => by rw [sq z h]; ring⟩,
      ⟨c, _, _, hc, ac.symm, bc.symm, e, fun z h => by rw [sq z h]; ring⟩]
  obtain ⟨κ, e⟩ := IsAlgClosed.exists_pow_nat_eq ((℘[L] ω - b) * (℘[L] ω - c))⁻¹ four_pos
  rw [← mul_eq_one_iff_eq_inv₀ (mul_ne_zero (sub_ne_zero.2 hb) (sub_ne_zero.2 hc))] at e
  refine ⟨_, κ, κ ^ 2 * (℘[L] ω - b + (℘[L] ω - c)), h.isMontgomeryCoord_of_ode (by rintro rfl; simp at e) (fun _ => rfl) fun z hz => ?_, ?_⟩
  · rw [sq _ hz]; linear_combination 4 * κ ^ 2 * (℘[L] (z + ω) - ℘[L] ω) * e
  · grw [map_mul, map_add, norm_mul, EllipticFunctions.Ser.add_le n.le le_rfl]
    have := congrArg (‖ι ·‖) e
    simp only [map_mul, norm_mul, map_pow, norm_pow, n, map_one, norm_one] at this ⊢
    exact ((pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 (by linear_combination this)).le

namespace IsMontgomeryCoord
variable (h : IsMontgomeryCoord L x κ a)
include h

theorem reg_odd {n : ℕ} (o : Odd n) (m : n * z ∈ L.lattice) : Reg x z := by
  obtain ⟨ω, k, r⟩ := h.pole
  obtain ⟨i, rfl⟩ := o
  exact (r z).2 fun e => k.ne (by convert sub_mem (sub_mem (nsmul_mem e (2 * i + 1)) m) (nsmul_mem k.two i) using 1; simp; ring)

theorem reg_mem (m : z ∈ L.lattice) : Reg x z := h.reg_odd odd_one (by simpa)

theorem reg_two (m : 2 * z ∉ L.lattice) : Reg x z := by
  obtain ⟨ω, k, r⟩ := h.pole
  exact (r z).2 fun e => m (by convert sub_mem (add_mem e e) k.two using 1; ring)

theorem frac {c : ℂ} (h0 : c ≠ 0) (hc : ∀ l ∈ L.lattice, c * l ∈ L.lattice) :
    ∃ P Q : ℂ[X], (∀ y, P.eval y = 0 → Q.eval y ≠ 0) ∧ Gen fun w => P.eval (x w) = x (c * w) * Q.eval (x w) := by
  obtain ⟨ω, k, r⟩ := h.pole
  obtain ⟨A, B, Q, Q0, -, e⟩ := h.rat _ (h.ell.scale h0 hc)
  refine lowest h.ell.mero (z := -ω) (P := A) (by simp [r]) Q0 ((e.and e.neg).mono fun w ⟨e, e'⟩ => ?_)
  have d := deriv_comp_neg x w
  simp only [mul_neg, h.even] at d e'
  linear_combination -(e + e' + B.eval (x w) * d) / 2

variable {K : Type} [Field K] [CharZero K] (ι : ℂ →+* K)

theorem tay : Tay ι x (tay ι x) := ⟨h.an 0 (h.reg_mem (zero_mem _)), rfl⟩

open EllipticFunctions.Ser in
theorem exists_jac : ∃ s, Jac (ι a) s ∧ PowerSeries.rescale (ι κ) (WeierstrassTaylor.tay ι x) = s ^ 2 := by
  have t := h.tay ι
  refine EllipticFunctions.Ser.exists_jac (by simp [rescale_eq_sb, h.zero 0 (reg t.an)]) (fun e => ?_) ?_
  · obtain ⟨ω, k, r⟩ := h.pole
    have := gen_eq h.ell.mero (.const 0) ((t.iff (.const 0)).1 (PowerSeries.rescale_injective (a := ι κ) (by simp [h.ne]) (by simpa)))
    exact (r (-ω)).1 ⟨0, tendsto_nhds_of_eventually_eq (this _)⟩ (by simp)
  · have := (((Tay.mk (ι := ι) t.an.deriv tay_deriv).poly ((C κ * X) ^ 2)).iff (t.poly (C 4 * X * (1 + C a * X + X ^ 2)))).2
      ((h.ell.mero 0).eventually_analyticAt.mono fun w k => by simpa using h.ode w (reg k))
    have := congrArg (sb (.C (ι κ) * .X)) this
    simp [rescale_eq_sb, derivative_sb, map_ofNat] at this ⊢
    linear_combination this

end IsMontgomeryCoord
end ArtinSoluble.L.Op.WeierstrassTaylor
