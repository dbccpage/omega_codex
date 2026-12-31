import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.PadicHodgeTheory.LegendreFrobenius.Adjugate
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.PadicHodgeTheory.LegendreFrobenius.IntegralCubic
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.KedlayaFrobenius.TransportMatrix

open Polynomial IsUltrametricDist Finset
noncomputable section
namespace MumfordTateTateForms.LG.Sd.R
open K
variable {p : ℕ} [hp : Fact p.Prime] {d d' : ℕ} {f g : ℂ_[p] → ℂ_[p]}
def Pl (d : ℕ) (f : ℂ_[p] → ℂ_[p]) : Prop := ∃ (c : ℤ) (P : ℤ[X]), c ≠ 0 ∧ P.natDegree ≤ d ∧ ∀ x, Gd x → aeval x P = c * f x
theorem Pl.of (a : Pl d f) (l : d ≤ d') (e : ∀ x, Gd x → g x = f x) : Pl d' g :=
  let ⟨c, P, u, v, w⟩ := a; ⟨c, P, u, v.trans l, fun x h => e x h ▸ w x h⟩
theorem Pl.pol (P : ℤ[X]) (l : P.natDegree ≤ d) : Pl (p := p) d (aeval · P) := ⟨1, P, one_ne_zero, l, by simp⟩
theorem Pl.rat (r : ℚ) : Pl (p := p) 0 fun _ => r := ⟨r.den, C r.num, by simp, by simp, fun x _ => by
  rw [aeval_C, eq_intCast]; simp only [Rat.cast_def r, Int.cast_natCast]; rw [mul_div_cancel₀ _ (by exact_mod_cast r.den_nz)]⟩
theorem Pl.mul (a : Pl d f) (b : Pl d' g) : Pl (d + d') fun x => f x * g x :=
  let ⟨c, P, u, v, w⟩ := a; let ⟨c', P', u', v', w'⟩ := b
  ⟨c * c', P * P', mul_ne_zero u u', natDegree_mul_le.trans (add_le_add v v'), fun x h => by rw [map_mul, w x h, w' x h]; push_cast; ring⟩
theorem Pl.add (a : Pl d f) (b : Pl d g) : Pl d fun x => f x + g x :=
  let ⟨c, P, u, v, w⟩ := a; let ⟨c', P', u', v', w'⟩ := b
  ⟨c * c', C c' * P + C c * P', mul_ne_zero u u', (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans v) ((natDegree_C_mul_le _ _).trans v')),
    fun x h => by simp only [map_add, map_mul, w x h, w' x h, eq_intCast, map_intCast]; push_cast; ring⟩
theorem Pl.sum {I : Type} (s : Finset I) {f : I → ℂ_[p] → ℂ_[p]} (a : ∀ i ∈ s, Pl d (f i)) : Pl d fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Pl.rat 0).of d.zero_le (by simp)
  | insert i s n ih => exact ((a i (mem_insert_self _ _)).add (ih fun j h => a j (mem_insert_of_mem h))).of le_rfl fun x _ => sum_insert n
theorem Pl.smul (r : ℚ) (a : Pl d f) : Pl d fun x => r * f x := ((Pl.rat r).mul a).of (by omega) fun _ _ => rfl
def dl (x : ℂ_[p]) : ℂ_[p] := (x * (x - 1)) ^ 2
theorem Pl.dl (n : ℕ) : Pl (p := p) (4 * n) fun x => dl x ^ n :=
  (Pl.pol (((X * (X - 1)) ^ 2) ^ n) (natDegree_pow_le_of_le n (show natDegree _ ≤ 4 by compute_degree))).of (by omega) (by simp [R.dl])

section
variable {t : O p} {ρ : FunctionalSequence p} (h : IsFn (X * (X - 1) * (X - C t)) ρ)
include h
theorem rec0 (i : ℕ) : (2 * i + 3) * ρ 0 (X ^ (i + 2)) = (2 * i + 2) * (1 + (t : ℂ_[p])) * ρ 0 (X ^ (i + 1)) - (2 * i + 1) * (t : ℂ_[p]) * ρ 0 (X ^ i) := by
  have := h.ex' 0 (X ^ i)
  have e1 : derivative (X ^ i) * (X * (X - 1) * (X - C t)) = (i : (O p)[X]) * (X ^ (i + 2) - C (1 + t) * X ^ (i + 1) + C t * X ^ i) := by
    cases i <;> simp [derivative_X_pow]; ring
  have e2 : X ^ i * derivative (X * (X - 1) * (X - C t)) = ((3 : ℕ) : (O p)[X]) * X ^ (i + 2) - ((2 : ℕ) : (O p)[X]) * (C (1 + t) * X ^ (i + 1)) + C t * X ^ i := by
    simp; ring
  simp only [e1, e2, h.nat, h.add, h.sub, h.smul] at this
  push_cast at this
  linear_combination this
theorem rec1 (n i : ℕ) {x : ℂ_[p]} (e : t = x) : (2 * n + 1) * (dl x * ρ (n + 1) (X ^ i)) = (2 * i - 6 * n + 1) * (2 * x ^ 2 - 2 * x + 2) * ρ n (X ^ (i + 1)) +
    ((2 * n + 1) * (-2 * x ^ 3 - 2) + (2 * i - 6 * n - 1) * (-2 * x ^ 3 + x ^ 2 + x - 2)) * ρ n (X ^ i) + 2 * i * (x * (x - 1) ^ 2) * ρ n (X ^ (i - 1)) := by
  subst e
  have a := h.ex n (C (2 * t ^ 2 - 2 * t + 2) * X ^ (i + 2) + C (-2 * t ^ 3 + t ^ 2 + t - 2) * X ^ (i + 1) + C (t * (t - 1) ^ 2) * X ^ i)
  have b := h.up n (C (-3 * (2 * t ^ 2 - 2 * t + 2)) * X ^ (i + 1) + C (-2 * t ^ 3 - 2 - 3 * (-2 * t ^ 3 + t ^ 2 + t - 2)) * X ^ i)
  have c := h.smul (n + 1) ((t * (t - 1)) ^ 2) (X ^ i)
  rw [show C ((t * (t - 1)) ^ 2) * X ^ i = X * (X - 1) * (X - C t) * (C (-3 * (2 * t ^ 2 - 2 * t + 2)) * X ^ (i + 1) +
    C (-2 * t ^ 3 - 2 - 3 * (-2 * t ^ 3 + t ^ 2 + t - 2)) * X ^ i) + (C (2 * t ^ 2 - 2 * t + 2) * X ^ (i + 2) + C (-2 * t ^ 3 + t ^ 2 + t - 2) * X ^ (i + 1) +
      C (t * (t - 1) ^ 2) * X ^ i) * derivative (X * (X - 1) * (X - C t)) by simp [map_ofNat]; ring, h.add, b] at c
  rw [derivative_add, derivative_add, derivative_C_mul, derivative_C_mul, derivative_C_mul, derivative_X_pow, derivative_X_pow, derivative_X_pow] at a
  simp only [h.add, h.smul, Nat.add_succ_sub_one, add_zero] at a c
  have t2 : ((2 : O p) : ℂ_[p]) = 2 := rfl
  have t3 : ((3 : O p) : ℂ_[p]) = 3 := rfl
  push_cast [t2, t3] at a c
  rw [dl]
  linear_combination -(2 * n + 1) * c - a
end
theorem odd_ne (n : ℕ) : (2 * n + 1 : ℂ_[p]) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
theorem monomial_case₂ (h2 : p ≠ 2) (b : Fin 2) (n i : ℕ) : Pl (p := p) (i + 4 * n) fun x => dl x ^ n * red (LegendreCubic₂ x) b n (X ^ i) := by
  induction n generalizing i with
  | zero =>
    induction i using Nat.twoStepInduction with
    | zero => exact (Pl.rat (if 0 = b then 1 else 0)).of le_rfl fun x g => by have := (cubic_condition_legendre_cubic h2 g).base 0 b; split_ifs at this ⊢ <;> simpa using this
    | one => exact (Pl.rat (if 1 = b then 1 else 0)).of (by omega) fun x g => by have := (cubic_condition_legendre_cubic h2 g).base 1 b; split_ifs at this ⊢ <;> simpa using this
    | more i u v =>
      refine (((((Pl.pol (d := 1) (1 + X) (by compute_degree)).mul v).smul (2 * i + 2)).add
        (((Pl.pol (d := 2) X (by simp)).mul u).smul (-(2 * i + 1)) |>.of (by omega) fun _ _ => rfl)).smul (2 * i + 3)⁻¹).of (by omega) fun x g => ?_
      have := rec0 ((cubic_condition_legendre_cubic h2 g).fn b) i
      have o := odd_ne (p := p) (i + 1)
      rw [toO_eq g.1.le] at this
      simp only [map_add, map_one, aeval_X]; push_cast at o ⊢
      rw [eq_inv_mul_iff_mul_eq₀ (fun e => o (by linear_combination e))]
      linear_combination this
  | succ n ih =>
    have k : ∀ (r : ℚ) (P : ℤ[X]) j, P.natDegree ≤ 3 → j ≤ i + 1 → Pl (p := p) (i + 4 * (n + 1)) fun x => r * (aeval x P * (dl x ^ n * red (LegendreCubic₂ x) b n (X ^ j))) :=
      fun r P j l l' => (((Pl.pol P l).mul (ih j)).smul r).of (by omega) fun _ _ => rfl
    refine (((((k (2 * i - 6 * n + 1) (2 * X ^ 2 - 2 * X + 2) (i + 1) (by compute_degree!) le_rfl).add (k (2 * n + 1) (-2 * X ^ 3 - 2) i (by compute_degree!) (by omega))).add
      (k (2 * i - 6 * n - 1) (-2 * X ^ 3 + X ^ 2 + X - 2) i (by compute_degree!) (by omega))).add
      (k (2 * i) (X * (X - 1) ^ 2) (i - 1) (by compute_degree!) (by omega))).smul (2 * n + 1)⁻¹).of le_rfl fun x g => ?_
    have := rec1 ((cubic_condition_legendre_cubic h2 g).fn b) n i (toO_eq g.1.le)
    simp only [map_add, map_one, aeval_X, map_sub, map_mul, map_pow, map_neg, map_ofNat]; push_cast
    rw [eq_inv_mul_iff_mul_eq₀ (odd_ne n)]
    linear_combination dl x ^ n * this

def Fm (d : ℕ) (R : ℂ_[p] → (O p)[X]) : Prop := (∀ x, (R x).natDegree ≤ d) ∧ ∀ i, Pl d fun x => (R x).coeff i
variable {R R' : ℂ_[p] → (O p)[X]}
theorem Fm.mono (a : Fm d R) (l : d ≤ d') : Fm d' R := ⟨fun x => (a.1 x).trans l, fun i => (a.2 i).of l fun _ _ => rfl⟩
theorem Fm.mul (a : Fm d R) (b : Fm d' R') : Fm (d + d') fun x => R x * R' x := ⟨fun x => natDegree_mul_le.trans (add_le_add (a.1 x) (b.1 x)), fun i =>
  (Pl.sum (antidiagonal i) fun j _ => (a.2 j.1).mul (b.2 j.2)).of le_rfl fun x _ => by rw [coeff_mul]; push_cast; rfl⟩
theorem Fm.sub (a : Fm d R) (b : Fm d R') : Fm d fun x => R x - R' x := ⟨fun x => (natDegree_sub_le _ _).trans (max_le (a.1 x) (b.1 x)), fun i =>
  ((a.2 i).add ((b.2 i).smul (-1))).of le_rfl fun x _ => by rw [coeff_sub]; push_cast; ring⟩
theorem Fm.xp (n : ℕ) : Fm (p := p) n fun _ => X ^ n := ⟨fun _ => natDegree_X_pow_le n, fun i =>
  (Pl.rat (if i = n then 1 else 0)).of n.zero_le fun x _ => by rw [coeff_X_pow]; split_ifs <;> simp⟩
theorem Fm.cp (n : ℕ) : Fm (p := p) n fun x => C (toO (x ^ n)) := ⟨fun _ => by simp, fun i =>
  ((Pl.pol (X ^ n) (natDegree_X_pow_le n)).smul (if i = 0 then 1 else 0)).of le_rfl fun x g => by
    rw [coeff_C]; split_ifs <;> simp [toO_eq (ple g.1.le n)]⟩
theorem Fm.pow (a : Fm d R) (k : ℕ) : Fm (k * d) fun x => R x ^ k := by
  induction k with
  | zero => simpa using Fm.xp (p := p) 0
  | succ k ih => simpa only [pow_succ, add_mul, one_mul] using ih.mul a
theorem Fm.q (n : ℕ) : Fm (p := p) (n + n + n) fun x => (LegendreCubic₂ (x ^ n)).comp (X ^ n) := by
  simpa [LegendreCubic₂] using ((Fm.xp n).mul ((Fm.xp n).sub ((Fm.xp 0).mono n.zero_le))).mul ((Fm.xp n).sub (Fm.cp (p := p) n))
theorem Fm.red (h2 : p ≠ 2) (a : Fm d R) (b : Fin 2) (n : ℕ) : Pl (2 * d + 4 * n) fun x => dl x ^ n * red (LegendreCubic₂ x) b n (R x) :=
  (Pl.sum (range (d + 1)) fun i l => ((a.2 i).mul (monomial_case₂ h2 b n i)).of (by have := mem_range.1 l; omega) fun _ _ => rfl).of le_rfl fun x g => by
    conv_lhs => rw [(R x).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (a.1 x)), ((cubic_condition_legendre_cubic h2 g).fn b).sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [((cubic_condition_legendre_cubic h2 g).fn b).smul]; ring
def LegendreAuxPolynomial (x : ℂ_[p]) : (O p)[X] := (LegendreCubic₂ (x ^ p)).comp (X ^ p) - LegendreCubic₂ x ^ p
theorem Fm.ex : Fm (p := p) (p * 3) LegendreAuxPolynomial := ((Fm.q p).mono (by omega)).sub (by simpa using (Fm.q (p := p) 1).pow p)
theorem ex_dvd {x : ℂ_[p]} (h : ‖x‖ ≤ 1) : C (p : O p) ∣ LegendreAuxPolynomial x := by
  have e : toO (x ^ p) = toO x ^ p := Subtype.ext (by push_cast; rw [toO_eq h, toO_eq (ple h p)])
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (X - 1 : (O p)[X]) 1
  obtain ⟨s, hs⟩ := exists_add_pow_prime_eq hp.out (X - C (toO x)) (C (toO x))
  rw [sub_add_cancel] at hr hs
  refine ⟨X ^ p * ((X - 1) * r * (X ^ p - C (toO x) ^ p) + (X - 1) ^ p * ((X - C (toO x)) * C (toO x) * s)), ?_⟩
  simp only [LegendreAuxPolynomial, LegendreCubic₂, e, mul_comp, sub_comp, X_comp, C_comp, one_comp, mul_pow, C_pow, map_natCast, pow_comp]
  linear_combination X ^ p * (X ^ p - C (toO x) ^ p) * hr + X ^ p * (X - 1) ^ p * hs
def tm (a b : Fin 2) (x : ℂ_[p]) (k : ℕ) : ℂ_[p] := sg (p := p) a b * ((bo 0 k : O p) : ℂ_[p]) * p * red (LegendreCubic₂ x) b (p * k + p / 2) (X ^ (p - 1 + p * a.1) * LegendreAuxPolynomial x ^ k)
theorem frobenius_matrix_entry_eq_tsum_terms (h2 : p ≠ 2) (a b : Fin 2) {x : ℂ_[p]} (g : Gd x) : CubicTransportElement p x (x ^ p) a b = ∑' k, tm a b x k := by
  simp only [CubicTransportElement, PullbackMatrix₂, pull, sh, pw, ← Ke.odd_p h2, tm, mul_assoc, tsum_mul_left, zero_add, derivative_X_pow, ((cubic_condition_legendre_cubic h2 g).fn b).smul, pow_comp, X_comp, pow_add, pow_mul]
  rfl
theorem norm_frobenius_factor_le (a b : Fin 2) : ‖sg (p := p) a b‖ ≤ 1 := by unfold sg; split_ifs <;> simp
theorem norm_frobenius_series_term_le (h5 : 5 ≤ p) (a b : Fin 2) {x : ℂ_[p]} (g : Gd x) (k : ℕ) : ‖tm a b x k‖ ≤ ((p : ℝ) ^ (k / 2))⁻¹ := by
  have c := cubic_condition_legendre_cubic (by omega) g
  have o := Ke.odd_p c.two
  obtain ⟨F, hF⟩ := ex_dvd g.1.le
  have d : F.natDegree ≤ p * 3 := by
    have := Fm.ex.1 x
    rwa [hF, natDegree_C_mul (by simp [hp.out.ne_zero])] at this
  have e1 : 2 * k + 1 ≤ p ^ ((k + 1) / 2) := by
    have := one_add_mul_le_pow (a := (4 : ℤ)) (by norm_num) ((k + 1) / 2)
    have : 1 + (k + 1) / 2 * 4 ≤ 5 ^ ((k + 1) / 2) := by exact_mod_cast this
    have := Nat.pow_le_pow_left h5 ((k + 1) / 2)
    omega
  have l := (c.fn b).le c (p * k + p / 2) (p / 2) ((k + 1) / 2) 1 (by rw [pow_succ']; nlinarith) (by rw [← o, pow_succ, pow_one]; nlinarith)
    (X ^ (p - 1 + p * a.1) * F ^ k) (natDegree_mul_le.trans ((add_le_add (natDegree_X_pow_le _) (natDegree_pow_le_of_le k d)).trans (by
      have : k * (p * 3) = 3 * (p * k) := by ring
      have : p * a.1 ≤ p * 1 := Nat.mul_le_mul_left _ (by omega)
      omega)))
  have m : max ‖red (LegendreCubic₂ x) b 0 1‖ ‖red (LegendreCubic₂ x) b 0 X‖ = 1 := by
    have h0 := c.base 0 b
    have h1 := c.base 1 b
    fin_cases b <;> simp at h0 h1 <;> simp [h0, h1]
  have q := p_pos (p := p)
  rw [tm, hF, mul_pow, ← C_pow, mul_left_comm, (c.fn b).smul, mul_assoc]
  refine mle (mle (norm_frobenius_factor_le a b) (O.le _)) ?_
  rw [norm_mul, norm_mul]; push_cast; rw [norm_pow, np]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (by positivity)) (by positivity)).trans_eq ?_
  have : (p : ℝ) ^ k = p ^ ((k + 1) / 2) * p ^ (k / 2) := by rw [← pow_add]; congr 1; omega
  rw [m, inv_pow, this]; field_simp
theorem legendre_matrix_entry_rationality (h2 : p ≠ 2) (a b : Fin 2) (K k : ℕ) (l : k < K) : Pl (p := p) (10 * K * p) fun x => dl x ^ (p * K) * tm a b x k := by
  have o := Ke.odd_p h2
  have l1 : p * (k + 1) ≤ p * K := Nat.mul_le_mul_left _ l
  have l2 : p * a.1 ≤ p * 1 := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show p * k + p / 2 ≤ p * K by rw [mul_add] at l1; omega)
  refine (((Pl.dl s).mul (((Fm.xp (p - 1 + p * a.1)).mul (Fm.ex.pow k)).red h2 b (p * k + p / 2))).smul
    ((if a = b then 1 else -1) * Ring.choose (-1 / 2 : ℚ) k * p)).of ?_ fun x g => ?_
  · have : k * (p * 3) = 3 * (p * k) := by ring
    have : 10 * K * p = 10 * (p * K) := by ring
    rw [mul_add] at l1; omega
  · have : ((bo 0 k : O p) : ℂ_[p]) = (Ring.choose (-1 / 2 : ℚ) k : ℚ) :=
      (congrArg (algebraMap ℚ_[p] ℂ_[p]) (Ke.binomial_cast_eq_choose_neg_half (hf_eq h2) k)).trans (map_ratCast _ _)
    rw [tm, this, hs, sg]; split_ifs <;> push_cast <;> ring
theorem norm_delta_pow_eq_one_of_good {x : ℂ_[p]} (g : Gd x) (n : ℕ) : ‖dl x ^ n‖ = 1 := by simp [dl, g.1, g.2]

theorem _root_.MumfordTateTateForms.LG.Sd.K.frobenius_rational : Rat CubicTransportElement := fun m => ⟨20 * m + 5, fun p hp l => by
  have q := p1 (p := p)
  have h5 : 5 ≤ p := by omega
  have h2 : p ≠ 2 := by omega
  have b1 : ∀ i j : ℕ, i ≤ j → ((p : ℝ) ^ j)⁻¹ ≤ ((p : ℝ) ^ i)⁻¹ := fun i j l => inv_anti₀ (by positivity) (pow_le_pow_right₀ q.le l)
  have k : ∀ s : Fin 2 × Fin 2, ∃ (d : ℤ) (P : ℤ[X]), ¬(p : ℤ) ∣ d ∧ P.natDegree ≤ 10 * (2 * m) * p ∧
      ∀ x : ℂ_[p], Gd x → aeval x P = d * ∑ k ∈ range (2 * m), dl x ^ (p * (2 * m)) * tm s.1 s.2 x k := fun s => by
    obtain ⟨c, P, u, v, w⟩ := Pl.sum (range (2 * m)) fun k l => legendre_matrix_entry_rationality h2 s.1 s.2 _ k (mem_range.1 l)
    exact clear _ _ (fun x g => norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ =>
      mle (norm_delta_pow_eq_one_of_good g _).le ((norm_frobenius_series_term_le h5 _ _ g k).trans (by simpa using b1 0 _ (Nat.zero_le _)))) _ c P rfl u v w
  choose d P u v w using k
  refine ⟨fun a b : Fin 2 => C (∏ s ∈ univ.erase (a, b), d s) * P (a, b), C (∏ s, d s) * ((X * (X - 1)) ^ 2) ^ (p * (2 * m)), (natDegree_C_mul_le _ _).trans
    ((natDegree_pow_le_of_le _ (show natDegree _ ≤ 4 by compute_degree)).trans (by nlinarith)),
    fun a b => (natDegree_C_mul_le _ _).trans ((v _).trans (by nlinarith)), fun x g => ?_⟩
  have e : aeval x (C (∏ s, d s) * ((X * (X - 1)) ^ 2) ^ (p * (2 * m))) = (∏ s, d s : ℤ) * dl x ^ (p * (2 * m)) := by
    rw [map_mul, aeval_C, eq_intCast]; simp [dl]
  have n : ‖((∏ s, d s : ℤ) : ℂ_[p]) * dl x ^ (p * (2 * m))‖ = 1 := by
    rw [norm_mul, norm_delta_pow_eq_one_of_good g, Int.cast_prod, norm_prod, prod_eq_one fun s _ => nz (u s), one_mul]
  rw [e]
  refine ⟨n, fun a b : Fin 2 => ?_⟩
  have sm : Summable (tm a b x) := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (by
    rw [Nat.cofinite_eq_atTop]
    exact squeeze_zero_norm (norm_frobenius_series_term_le h5 a b g) (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt q).comp
      (Nat.tendsto_div_const_atTop two_ne_zero))))
  rw [frobenius_matrix_entry_eq_tsum_terms h2 a b g, ← sm.sum_add_tsum_nat_add (2 * m), map_mul, aeval_C, eq_intCast, w _ x g, ← mul_sum, ← mul_assoc, ← Int.cast_mul,
    prod_erase_mul _ _ (mem_univ _), ← mul_assoc, ← mul_sub, sub_add_cancel_left]
  exact mle n.le (by rw [norm_neg]; exact norm_tsum_le_of_forall_le fun k => (norm_frobenius_series_term_le h5 a b g _).trans (b1 _ _ (by omega)))⟩

end MumfordTateTateForms.LG.Sd.R
