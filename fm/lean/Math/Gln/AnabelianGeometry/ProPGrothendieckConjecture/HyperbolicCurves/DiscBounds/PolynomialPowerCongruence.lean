import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Polynomial
variable {O k : Type} [CommRing O] [IsDomain O] [Field k] {r : O →+* k} {ϖ : O} {p e : ℕ}

theorem exponent_eq_of_pow_mul_eq_pow_mul (w0 : ϖ ≠ 0) (hr : r ϖ = 0) {a b : ℕ} {x y : O} (hx : r x ≠ 0) (hy : r y ≠ 0) (h : ϖ ^ a * x = ϖ ^ b * y) : a = b := by
  wlog l : a < b generalizing a b x y
  · rcases (not_lt.1 l).eq_or_lt with l | l
    · exact l.symm
    · exact (this hy hx h.symm l).symm
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt l
  rw [add_assoc, pow_add, mul_assoc] at h
  have := mul_left_cancel₀ (pow_ne_zero _ w0) h
  exact absurd (by rw [this]; simp [hr]) hx

theorem prime_dvd_of_pow_dvd_add_sub_mul_pow (hp : p.Prime) (w0 : ϖ ≠ 0) (hr : ∀ x, r x = 0 ↔ ϖ ∣ x) (he : ϖ ^ ((p - 1) * e) ∣ p) {n : ℕ} {y u w : O} (hy : r y ≠ 0) (hw : r w ≠ 0)
    (hn : n < p * e) (h : ϖ ^ (p * e) ∣ y + ϖ ^ n * w - y * u ^ p) : p ∣ n := by
  classical
  have r0 : r ϖ = 0 := (hr _).2 dvd_rfl
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [Nat.add_sub_cancel] at he
  obtain ⟨s, hs⟩ := he
  obtain ⟨t, ht⟩ := h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hn
  have e1 : ϖ ^ n * (w - ϖ ^ (m + 1) * t) = y * (u ^ (q + 1) - 1) := by
    rw [hm] at ht; linear_combination ht
  have w1 : r (w - ϖ ^ (m + 1) * t) ≠ 0 := by simpa [r0] using hw
  set j := Nat.findGreatest (fun j => ϖ ^ j ∣ u - 1) e with hj
  obtain ⟨v, hv⟩ : ϖ ^ j ∣ u - 1 := Nat.findGreatest_spec (P := fun j => ϖ ^ j ∣ u - 1) (Nat.zero_le e) (by simp)
  obtain ⟨c, hc⟩ := exists_add_pow_prime_eq hp 1 (ϖ ^ j * v)
  rw [← hv, add_sub_cancel, hv, hs] at hc
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.findGreatest_le (P := fun j => ϖ ^ j ∣ u - 1) e)
  rw [← hj] at hd
  have e2 : y * (u ^ (q + 1) - 1) = ϖ ^ ((q + 1) * j) * (y * (v ^ (q + 1) + ϖ ^ (q * d) * s * v * c)) := by
    rw [hc, hd]; ring
  rcases Nat.eq_zero_or_pos d with d0 | d0
  · rw [e2, d0, ← show e = j by omega, hm, add_assoc, pow_add ϖ n, mul_assoc] at e1
    have := mul_left_cancel₀ (pow_ne_zero _ w0) e1
    exact absurd (by rw [this]; simp [r0]) w1
  · have v0 : r v ≠ 0 := fun o => by
      refine Nat.findGreatest_is_greatest (P := fun j => ϖ ^ j ∣ u - 1) (k := j + 1) (n := e) (by omega) (by omega) ?_
      show ϖ ^ (j + 1) ∣ u - 1
      rw [hv, pow_succ]; exact mul_dvd_mul_left _ ((hr _).1 o)
    have q0 : q * d ≠ 0 := mul_ne_zero (by rintro rfl; exact Nat.not_prime_one hp) d0.ne'
    exact ⟨j, exponent_eq_of_pow_mul_eq_pow_mul (r := r) w0 r0 w1 (by simp [r0, q0, hy, v0]) (e1.trans e2)⟩

def classValuesDifferByPow {T : Type} (ϖ : O) (p e : ℕ) (cl : O → T) (g : O[X]) : Prop := ∀ z z', cl z = cl z' → ∃ u, ϖ ^ (p * e) ∣ g.eval z - g.eval z' * u ^ p

theorem prime_dvd_of_separated_points {T : Type} [Finite T] [Infinite k] (hp : p.Prime) (w0 : ϖ ≠ 0) (hr : ∀ x, r x = 0 ↔ ϖ ∣ x) (he : ϖ ^ ((p - 1) * e) ∣ p) {cl : O → T}
    {a : O[X]} {i m : ℕ} (H : classValuesDifferByPow ϖ p e cl (1 + C ϖ ^ (i + 1) * a)) (hn : i + 1 + m < p * e) (z : k → O)
    (hz : ∀ c c', ∃ w, a.eval (z c) - a.eval (z c') = ϖ ^ m * w ∧ (r w = 0 → c = c')) : p ∣ i + 1 + m := by
  obtain ⟨c, c', ne, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun c => cl (z c))
  obtain ⟨u, hu⟩ := H _ _ h
  obtain ⟨w, hw, w1⟩ := hz c c'
  refine prime_dvd_of_pow_dvd_add_sub_mul_pow (y := eval (z c') (1 + C ϖ ^ (i + 1) * a)) (u := u) hp w0 hr he (by simp [(hr _).2 dvd_rfl]) (mt w1 ne) hn ?_
  convert hu using 2
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_one]
  linear_combination - ϖ ^ (i + 1) * hw

theorem exists_pow_correction_succ {T : Type} [Finite T] [IsAlgClosed k] (hp : p.Prime) (p2 : p ≠ 2) (w0 : ϖ ≠ 0) (hr : ∀ x, r x = 0 ↔ ϖ ∣ x) (rs : Function.Surjective r)
    (he : ϖ ^ ((p - 1) * e) ∣ p) {cl : O → T} {a : O[X]} {i : ℕ} (H : classValuesDifferByPow ϖ p e cl (1 + C ϖ ^ (i + 1) * a)) (a0 : a.coeff 0 = 0) (hi : i + 1 < p * e) :
    ∃ b : O[X], C ϖ ^ (i + 2) ∣ (1 + C ϖ ^ (i + 1) * a) * (1 + C ϖ * X * b) ^ p - 1 := by
  have r0 : r ϖ = 0 := (hr _).2 dvd_rfl
  have cd : ∀ f : O[X], f.map r = 0 → C ϖ ∣ f := fun f h => (C_dvd_iff_dvd_coeff _ _).2 fun n => (hr _).1 (by rw [← coeff_map, h, coeff_zero])
  have ev : ∀ (f : O[X]) x, r (f.eval x) = (f.map r).eval (r x) := fun f x => by rw [eval_map, eval₂_hom]
  choose s hs using rs
  by_cases hd : p ∣ i + 1
  swap
  · have : a.map r = 0 := by
      by_contra ne
      have dg : ∀ c, (a.map r - C c).degree ≠ 0 := fun c h => ne (by
        ext n
        rcases n with _ | n
        · simp [a0]
        · have := coeff_eq_zero_of_degree_lt (p := a.map r - C c) (n := n + 1) (by rw [h]; exact_mod_cast n.succ_pos)
          simpa using this)
      choose t ht using fun c => IsAlgClosed.exists_root _ (dg c)
      have ht' : ∀ c, (a.map r).eval (t c) = c := fun c => by simpa [sub_eq_zero] using ht c
      refine hd (prime_dvd_of_separated_points (m := 0) hp w0 hr he H hi (fun c => s (t c)) fun c c' => ⟨_, (one_mul _).symm.trans (by rw [pow_zero]), fun h => ?_⟩)
      rwa [map_sub, ev, ev, hs, hs, ht', ht', sub_eq_zero] at h
    obtain ⟨b, rfl⟩ := cd _ this
    exact ⟨0, b, by simp; ring⟩
  obtain ⟨j, hj⟩ := hd
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by rcases j with _ | j <;> simp_all⟩
  have je : j + 1 < e := Nat.lt_of_mul_lt_mul_left (hj ▸ hi)
  have p3 := hp.two_le
  have e0 : (p - 1) * e ≠ 0 := mul_ne_zero (by omega) (by omega)
  have := Fact.mk hp
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast r, hr]; exact (dvd_pow_self _ e0).trans he)
  have da : derivative (a.map r) = 0 := by
    by_contra ne
    obtain ⟨t, ht⟩ : ∃ t, (derivative (a.map r)).eval t ≠ 0 := by
      by_contra h
      push Not at h
      exact ne (Polynomial.funext fun x => by simp only [h, eval_zero])
    have lt : i + 1 + 1 < p * e := by
      have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt je)
      rw [Nat.mul_succ] at this; omega
    have := prime_dvd_of_separated_points (m := 1) hp w0 hr he H lt (fun c => s t + ϖ * s c) fun c c' => by
      obtain ⟨x, hx⟩ := a.binomExpansion (s t) (ϖ * s c)
      obtain ⟨x', hx'⟩ := a.binomExpansion (s t) (ϖ * s c')
      refine ⟨a.derivative.eval (s t) * (s c - s c') + ϖ * (x * s c ^ 2 - x' * s c' ^ 2), by rw [hx, hx']; ring, fun h => ?_⟩
      rw [map_add, map_mul, map_mul, r0, zero_mul, add_zero, ev, ← derivative_map, hs, map_sub, hs, hs] at h
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ht)
    rw [hj, Nat.dvd_add_right (dvd_mul_right _ _)] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  obtain ⟨β, hβ⟩ : ∃ β : k[X], β ^ p = a.map r := by
    obtain ⟨β, hβ⟩ := map_surjective _ (surjective_frobenius k p) (contract p (a.map r))
    exact ⟨β, by rw [← map_frobenius_expand, map_expand, hβ, expand_contract p da hp.ne_zero]⟩
  have β0 : β.coeff 0 = 0 := by
    have := congrArg (eval 0) hβ
    rw [eval_pow, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_map, a0, map_zero (F := _ →+* _)] at this
    exact pow_eq_zero_iff hp.ne_zero |>.1 (by first | exact (this) | apply (this) | (unfold MvPolynomial.coeff at *; exact (this)))
  obtain ⟨γ, rfl⟩ := X_dvd_iff.2 β0
  obtain ⟨b, rfl⟩ := map_surjective r (fun y => ⟨s y, hs y⟩) γ
  obtain ⟨f, hf⟩ := cd (a - (X * b) ^ p) (by simp [← hβ])
  obtain ⟨c, hc⟩ := exists_add_pow_prime_eq hp 1 (-(C ϖ ^ (j + 1) * (X * b)))
  rw [(hp.odd_of_ne_two p2).neg_pow, mul_pow, ← pow_mul, mul_comm (j + 1), ← hj, one_pow] at hc
  have hP : C ϖ ^ (i + 2) ∣ (p : O[X]) * C ϖ ^ (j + 1) := by
    have := map_dvd C he
    rw [map_pow, map_natCast] at this
    refine (pow_dvd_pow _ ?_).trans ((pow_add _ _ _).dvd.trans (mul_dvd_mul_right this _))
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have := Nat.mul_le_mul_left (q + 1) (Nat.succ_le_of_lt je)
    show _ ≤ (q + 1) * e + _
    simp only [Nat.succ_eq_add_one] at this
    nlinarith
  obtain ⟨d, hd⟩ := hP
  refine ⟨-(C ϖ ^ j * b), f - C ϖ ^ i * a * (X * b) ^ p - (1 + C ϖ ^ (i + 1) * a) * d * (X * b) * c, ?_⟩
  rw [show C ϖ * X * -(C ϖ ^ j * b) = -(C ϖ ^ (j + 1) * (X * b)) by ring, hc]
  generalize (X * b) ^ p = B at *
  linear_combination C ϖ ^ (i + 1) * hf - (1 + C ϖ ^ (i + 1) * a) * (X * b) * c * hd

theorem auxiliary_conclusion {T : Type} [Finite T] [IsAlgClosed k] (hp : p.Prime) (p2 : p ≠ 2) (w0 : ϖ ≠ 0) (hr : ∀ x, r x = 0 ↔ ϖ ∣ x) (rs : Function.Surjective r)
    (ru : ∀ x, r x ≠ 0 → IsUnit x) (he : ϖ ^ ((p - 1) * e) ∣ p) {cl : O → T} {g : O[X]} (H : classValuesDifferByPow ϖ p e cl g) (g0 : g.coeff 0 = 1) (g1 : C ϖ ∣ g - 1)
    (i : ℕ) (hi : i + 1 ≤ p * e) : ∃ b : O[X], C ϖ ^ (i + 1) * X ∣ g * (1 + C ϖ * X * b) ^ p - 1 := by
  have r0 : r ϖ = 0 := (hr _).2 dvd_rfl
  have up : ∀ n b, C ϖ ^ n ∣ g * (1 + C ϖ * X * b) ^ p - 1 → C ϖ ^ n * X ∣ g * (1 + C ϖ * X * b) ^ p - 1 := by
    rintro n b ⟨a, ha⟩
    have := congrArg (eval 0) ha
    rw [coeff_zero_eq_eval_zero] at g0
    simp [g0, w0] at this
    rw [ha]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 (by rw [coeff_zero_eq_eval_zero, this]))
  induction i with
  | zero => exact ⟨0, up _ _ (by simpa using g1)⟩
  | succ i ih =>
    obtain ⟨b, a, ha⟩ := ih (by omega)
    have e1 : 1 + C ϖ ^ (i + 1) * (X * a) = g * (1 + C ϖ * X * b) ^ p := by linear_combination -ha
    obtain ⟨b', hb⟩ := exists_pow_correction_succ (a := X * a) (i := i) (cl := cl) hp p2 w0 hr rs he (fun z z' h => by
      obtain ⟨u, hu⟩ := H z z' h
      obtain ⟨v, hv⟩ := (ru (eval z' (1 + C ϖ * X * b)) (by simp [r0])).exists_right_inv
      refine ⟨u * v * eval z (1 + C ϖ * X * b), ?_⟩
      rw [e1, eval_mul, eval_mul, eval_pow, eval_pow]
      convert hu.mul_right (eval z (1 + C ϖ * X * b) ^ p) using 1
      have : eval z' (1 + C ϖ * X * b) ^ p * v ^ p = 1 := by rw [← mul_pow, hv, one_pow]
      rw [mul_pow, mul_pow]
      linear_combination -(eval z' g * u ^ p * eval z (1 + C ϖ * X * b) ^ p) * this) (by simp) (by omega)
    refine ⟨b + b' + C ϖ * X * b * b', up _ _ ?_⟩
    rw [e1, mul_assoc g, ← mul_pow] at hb
    convert hb using 4
    ring
end ProPGrothendieck.HyperbolicCurves
