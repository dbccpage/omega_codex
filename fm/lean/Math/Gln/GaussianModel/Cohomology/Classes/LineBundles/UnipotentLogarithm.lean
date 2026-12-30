import Gln.GaussianModel.Cohomology.Classes.LineBundles.Defs
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.Polynomial.Pochhammer

namespace GaussianCohomology.Log
open Finset Polynomial Filter

theorem unipotentLog_eq_sum {A : Type*} [Ring A] [Algebra ℝ A] {u : A} {n : ℕ} (h : (1 - u) ^ (n + 1) = 0) :
    unipotentLog u = -∑ j ∈ range n, (j + 1 : ℝ)⁻¹ • (1 - u) ^ (j + 1) := by
  rw [unipotentLog, finsum_eq_sum_of_support_subset]
  exact fun j m => mem_range.2 (not_le.1 fun l => m (by simp [pow_eq_zero_of_le (Nat.succ_le_succ l) h]))

theorem map_unipotentLog {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) {u : A} (h : IsNilpotent (1 - u)) :
    φ (unipotentLog u) = unipotentLog (φ u) := by
  obtain ⟨n, h⟩ := h
  replace h := pow_eq_zero_of_le n.le_succ h
  rw [unipotentLog_eq_sum h, unipotentLog_eq_sum (u := φ u) (n := n) (by simpa using congr(φ $h))]
  simp

variable {A : Type*} [CommRing A] [Algebra ℝ A] {u v a b : A} {n : ℕ}

theorem exists_polynomial (h : IsNilpotent (1 - u)) : ∃ P : A[X], (∀ n : ℕ, P.eval (n : A) = u ^ n) ∧ P.coeff 1 = unipotentLog u := by
  obtain ⟨d, h⟩ := h
  have key (i : ℕ) : (descPochhammer A (i + 1)).coeff 1 = ((-1) ^ i * i.factorial : ℝ) • 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have z : (descPochhammer A (i + 1)).coeff 0 = 0 := by simp [descPochhammer_succ_left]
      rw [descPochhammer_succ_right, mul_sub, coeff_sub, coeff_mul_X, z, coeff_mul_natCast, ih, ← nsmul_eq_mul', Nat.factorial_succ]
      push_cast; module
  rw [unipotentLog_eq_sum (pow_eq_zero_of_le d.le_succ h)]
  obtain ⟨u, rfl⟩ : ∃ v, u = 1 - v := ⟨1 - u, by ring⟩
  rw [sub_sub_cancel] at h ⊢
  refine ⟨∑ i ∈ range (d + 1), C (((-1) ^ i / i.factorial : ℝ) • u ^ i) * descPochhammer A i, fun n => ?_, ?_⟩
  · have e (i : ℕ) : (((-1) ^ i / i.factorial : ℝ) • u ^ i) * (n.descFactorial i : A) = (-u) ^ i * n.choose i := by
      rw [← nsmul_eq_mul', ← nsmul_eq_mul', Nat.descFactorial_eq_factorial_mul_choose, ← neg_one_smul ℝ u, _root_.smul_pow]
      match_scalars; field_simp
    simp only [eval_finsetSum, eval_C_mul, descPochhammer_eval_eq_descFactorial, e]
    rw [sub_eq_neg_add, add_pow]; simp only [one_pow, mul_one]
    refine sum_congr_of_eq_on_inter (fun i _ m => ?_) (fun i _ m => ?_) fun _ _ _ => rfl <;> rw [Finset.mem_range] at m
    · simp [Nat.choose_eq_zero_of_lt (show n < i by omega)]
    · simp [neg_pow u, pow_eq_zero_of_le (show d ≤ i by omega) h]
  · simp only [finsetSum_coeff, coeff_C_mul]
    rw [sum_range_succ', descPochhammer_zero, coeff_one, ite_eq_right one_ne_zero, mul_zero, add_zero, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [key, mul_smul_one, Nat.factorial_succ]
    match_scalars; rcases neg_one_pow_eq_or ℝ i with e | e <;> rw [pow_succ, e] <;> field_simp

theorem polynomial_eq_zero {P : A[X]} (h : ∀ᶠ n : ℕ in atTop, P.eval (n : A) = 0) : P = 0 := by
  ext i
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_
  have : ∑ j ∈ P.support, monomial j (φ (P.coeff j)) = 0 := by
    refine eq_zero_of_infinite_isRoot _ (((Nat.frequently_atTop_iff_infinite.1 h.frequently).image Nat.cast_injective.injOn).mono ?_)
    rintro _ ⟨n, e : _ = _, rfl⟩
    simp only [eval_eq_sum, Polynomial.sum, ← Nat.cast_pow, ← nsmul_eq_mul'] at e
    have := congr(φ $e)
    simp only [map_sum, map_nsmul] at this
    simpa [eval_finsetSum, mul_comm] using this
  by_cases z : P.coeff i = 0
  · simp [z]
  · simpa [coeff_monomial, z] using congr(($this).coeff i)

omit [Algebra ℝ A] in
theorem unipotent_mul (h : IsNilpotent (1 - u)) (h' : IsNilpotent (1 - v)) : IsNilpotent (1 - u * v) := by
  rw [show 1 - u * v = (1 - u) + u * (1 - v) by ring]
  exact (nilradical A).add_mem h (Ideal.mul_mem_left _ _ h')

theorem unipotentLog_mul (h : IsNilpotent (1 - u)) (h' : IsNilpotent (1 - v)) : unipotentLog (u * v) = unipotentLog u + unipotentLog v := by
  obtain ⟨P, p, p'⟩ := exists_polynomial h
  obtain ⟨Q, q, q'⟩ := exists_polynomial h'
  obtain ⟨S, s, s'⟩ := exists_polynomial (unipotent_mul h h')
  obtain rfl : S = P * Q := sub_eq_zero.1 (polynomial_eq_zero (by simp [p, q, s, mul_pow]))
  have p := p 0; have q := q 0
  simp only [Nat.cast_zero, ← coeff_zero_eq_eval_zero, pow_zero] at p q
  rw [← s', mul_coeff_one, p, q, p', q']; ring

theorem associated (h : IsNilpotent (1 - u)) : Associated (1 - u) (unipotentLog u) := by
  obtain ⟨n, e⟩ := id h
  have := (((Commute.all _ (∑ j ∈ range n, (j + 1 + 1 : ℝ)⁻¹ • (1 - u) ^ j)).isNilpotent_mul_right h).isUnit_add_one).neg
  refine ⟨this.unit, ?_⟩
  rw [unipotentLog_eq_sum (n := n + 1) (pow_eq_zero_of_le (by omega) e), sum_range_succ', IsUnit.unit_spec, mul_neg, mul_add]
  simp [mul_sum, pow_succ']

theorem pow_eq_zero_iff (h : IsNilpotent (1 - u)) : unipotentLog u ^ n = 0 ↔ (1 - u) ^ n = 0 := ((associated h).pow_pow (n := n)).eq_zero_iff.symm

theorem unipotentLog_pow (h : IsNilpotent (1 - u)) (n : ℕ) : IsNilpotent (1 - u ^ n) ∧ unipotentLog (u ^ n) = n • unipotentLog u := by
  induction n with
  | zero => simp [unipotentLog]
  | succ n ih => rw [pow_succ, unipotentLog_mul ih.1 h, ih.2, succ_nsmul]; exact ⟨unipotent_mul ih.1 h, rfl⟩

theorem exp_unipotentLog (h : (1 - u) ^ n = 0) : ∑ j ∈ range n, (j.factorial : ℝ)⁻¹ • unipotentLog u ^ j = u := by
  let _ : Module ℚ A := .compHom A (algebraMap ℚ ℝ)
  have ex {a : A} {n} (h : a ^ n = 0) : IsNilpotent.exp a = ∑ j ∈ range n, (j.factorial : ℝ)⁻¹ • a ^ j :=
    (IsNilpotent.exp_eq_sum h).trans (sum_congr rfl fun j _ => congrArg (· • a ^ j) (show algebraMap ℚ ℝ _ = _ by simp))
  have un {a : A} (h : IsNilpotent a) : IsNilpotent (1 - IsNilpotent.exp a) := by simpa using h.isNilpotent_exp_sub_one.neg
  have lg {a : A} (h : IsNilpotent a) : unipotentLog (IsNilpotent.exp a) = a := by
    obtain ⟨P, p, p'⟩ := exists_polynomial (un h)
    obtain ⟨d, e⟩ := id h
    have pw (m : ℕ) : IsNilpotent.exp a ^ m = IsNilpotent.exp (m • a) := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, succ_nsmul, IsNilpotent.exp_add_of_commute (.all ..) (h.smul m) h]
    obtain rfl : P = ∑ j ∈ range (d + 2), monomial j ((j.factorial : ℝ)⁻¹ • a ^ j) := sub_eq_zero.1 <| polynomial_eq_zero <| .of_forall fun m => by
      rw [eval_sub, p, pw, ex (n := d + 2) (by simp [mul_pow, pow_add, e])]
      simp [eval_finsetSum, mul_pow, mul_comm]
    simp [← p', coeff_monomial]
  have z := (pow_eq_zero_iff ⟨n, h⟩).2 h
  have m := (IsNilpotent.mk _ n z).neg
  have := (associated (unipotent_mul ⟨n, h⟩ (un m))).eq_zero_iff.2 (by rw [unipotentLog_mul ⟨n, h⟩ (un m), lg m, add_neg_cancel])
  rw [← ex z]
  linear_combination IsNilpotent.exp (unipotentLog u) * this + u * IsNilpotent.exp_mul_exp_neg_self ⟨n, z⟩

theorem pow_of_ray (h : ∀ᶠ m : ℕ in atTop, (a + m • b) ^ n = 0) : a ^ n = 0 := by
  have : (C a + X * C b) ^ n = 0 := polynomial_eq_zero (h.mono fun m e => by rwa [eval_pow, eval_add, eval_mul, eval_C, eval_C, eval_X, ← nsmul_eq_mul])
  simpa using congrArg (eval (0 : A)) this

universe w in
theorem exists_todd (n : ℕ) : ∃ p q : ℝ[X], p.coeff 0 = 1 ∧ q.coeff 0 = 1 ∧ ∀ {A : Type w} [Ring A] [Algebra ℝ A] {a u : A}, a ^ (n + 1) = 0 →
    u = ∑ j ∈ range (n + 2), (j.factorial : ℝ)⁻¹ • (-a) ^ j → (1 - u = a * p.aeval a ∧ a = (1 - u) * q.aeval a) ∧ a ^ n = (1 - u) ^ n := by
  obtain ⟨p, p0, e⟩ : ∃ p : ℝ[X], p.eval 0 = 1 ∧ 1 - ∑ j ∈ range (n + 2), (j.factorial : ℝ)⁻¹ • (-X) ^ j = X * p :=
    ⟨∑ j ∈ range (n + 1), ((j + 1).factorial : ℝ)⁻¹ • (-X) ^ j, by simp [eval_finsetSum, sum_range_succ'], by rw [sum_range_succ']; simp [mul_sum, pow_succ']⟩
  obtain ⟨r, hr⟩ : X ∣ 1 - p := X_dvd_iff.2 (by simp [coeff_zero_eq_eval_zero, p0])
  obtain ⟨s, hs⟩ : X ∣ p ^ n - 1 := X_dvd_iff.2 (by rw [coeff_zero_eq_eval_zero]; simp [p0])
  obtain ⟨q, q0, b⟩ : ∃ q : ℝ[X], q.eval 0 = 1 ∧ X = X * p * q + X ^ (n + 1) * (X * r ^ (n + 1)) :=
    ⟨∑ j ∈ range (n + 1), (1 - p) ^ j, by simp [eval_finsetSum, p0], by linear_combination X * (congr($hr ^ (n + 1)) - mul_neg_geom_sum (1 - p) (n + 1))⟩
  have c : X ^ n + X ^ (n + 1) * s = (X * p) ^ n := by linear_combination -X ^ n * hs
  refine ⟨p, q, by rwa [coeff_zero_eq_eval_zero], by rwa [coeff_zero_eq_eval_zero], fun {A _ _ a u} z h => ?_⟩
  rw [show 1 - u = a * p.aeval a by simpa [h] using congr(aeval a $e)]
  exact ⟨⟨rfl, by simpa [z] using congr(aeval a $b)⟩, by simpa [z] using congr(aeval a $c)⟩

end GaussianCohomology.Log
