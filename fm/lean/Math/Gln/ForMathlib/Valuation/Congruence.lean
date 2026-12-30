import Gln.ForMathlib.Compatibility02.Lemmas

namespace Valuation

section Elements

variable {R K Γ ι : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation R Γ) {r : Γ}

theorem map_intCast_le_one (n : ℤ) : v n ≤ 1 := intCast_mem v.integer n

theorem le_one_of_isIntegral {x : R} (hx : IsIntegral ℤ x) : v x ≤ 1 :=
  (integer.integers v).mem_of_integral hx.tower_top

theorem map_natCast_le_of_dvd {m n : ℕ} (dvd : m ∣ n) : v n ≤ v m := by
  obtain ⟨k, rfl⟩ := dvd
  simpa using mul_le_of_le_one_right' (a := v m) (natCast_mem v.integer k)

theorem map_natCast_eq_one_of_dvd {m n : ℕ} (dvd : m ∣ n) (unit : v n = 1) : v m = 1 :=
  le_antisymm (natCast_mem v.integer m) (unit.ge.trans (v.map_natCast_le_of_dvd dvd))

theorem map_intCast_eq_one_of_isCoprime {a b : ℤ} (coprime : IsCoprime a b) (lt : v a < 1) :
    v b = 1 := by
  obtain ⟨x, y, bezout⟩ := coprime
  have small (x : ℤ) {a : ℤ} (lt : v a < 1) : v (x * a : ℤ) < 1 := by
    simpa using Right.mul_lt_one_of_le_of_lt (v.map_intCast_le_one x) lt
  refine (v.map_intCast_le_one b).eq_of_not_lt fun lt' ↦ ?_
  simpa [← Int.cast_add, bezout, -Int.cast_mul] using v.map_add_lt (small x lt) (small y lt')

theorem map_natCast_eq_one_iff {p : ℕ} (prime : p.Prime) (lt : v p < 1) {n : ℕ} :
    v n = 1 ↔ ¬ p ∣ n :=
  ⟨fun unit dvd ↦ lt.ne (v.map_natCast_eq_one_of_dvd dvd unit), fun not_dvd ↦ mod_cast
    v.map_intCast_eq_one_of_isCoprime (prime.coprime_iff_not_dvd.2 not_dvd).isCoprime (mod_cast lt)⟩

theorem map_natCast_eq_one_of_charP_of_ne_zero (p : ℕ) [Fact p.Prime] [CharP R p] {n : ℕ}
    (ne : (n : R) ≠ 0) : v n = 1 :=
  (v.map_natCast_eq_one_iff Fact.out (by simp)).2 ((CharP.cast_eq_zero_iff R p _).not.1 ne)

theorem pow_le_map_factorial {m : ℕ} (hm : v m ≠ 1) (n : ℕ) : v m ^ n ≤ v n.factorial := by
  induction m using induction_on_primes with
  | zero => cases n <;> simp
  | one => simp at hm
  | prime_mul l m hl ih =>
    obtain unit | lt := (show v l ≤ 1 from natCast_mem v.integer l).eq_or_lt
    ·
      simp_all
    calc v (l * m : ℕ) ^ n ≤ v l ^ n := by grw [v.map_natCast_le_of_dvd (dvd_mul_right l m)]
      _ ≤ v l ^ n.factorial.factorization l := pow_le_pow_right_of_le_one' lt.le
        ((Nat.factorization_factorial_le_div_pred hl n).trans (Nat.div_le_self ..))
      _ = v n.factorial := by
        conv_rhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n.factorial l]
        simp [(v.map_natCast_eq_one_iff hl lt).2 (Nat.not_dvd_ordCompl hl n.factorial_ne_zero)]

theorem map_mul_sub_mul_lt {x x' y y' : R} {A B : Γ} (hx : v (x' - x) < A) (hy : v (y' - y) < B)
    (x_le : v x ≤ A) (y_le : v y ≤ B) : v (x' * y' - x * y) < A * B := by
  have y'_le : v y' ≤ B := by simpa using v.map_add_le hy.le y_le
  rw [show x' * y' - x * y = (x' - x) * y' + x * (y' - y) by ring]
  refine v.map_add_lt ?_ ?_
  · grw [map_mul, y'_le]
    exact mul_lt_mul_of_pos_right hx (zero_le.trans_lt hy)
  · grw [map_mul, x_le]
    exact mul_lt_mul_of_pos_left hy (zero_le.trans_lt hx)

theorem map_pow_sub_pow_lt {a b : R} {γ : Γ} (lt : v (a - b) < γ) (le : v b ≤ γ) (n : ℕ) :
    v (a ^ n - b ^ n) < γ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ] using v.map_mul_sub_mul_lt ih lt (by grw [map_pow, le]) le

theorem map_prod_sub_prod_lt {s : Finset ι} {x y : ι → R}
    (close : ∀ i ∈ s, v (x i - y i) < 1 ∧ v (y i) ≤ 1) :
    v (∏ i ∈ s, x i - ∏ i ∈ s, y i) < 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    obtain ⟨⟨lt, le⟩, rest⟩ := (Finset.forall_mem_cons ..).1 close
    simpa using v.map_mul_sub_mul_lt lt (ih rest) le (prod_mem (S := v.integer) (rest · · |>.2))

theorem map_aeval_sub_eval_lt_one {A : Type*} [CommRing A] [Algebra A R]
    (integral : ∀ a, v (algebraMap A R a) ≤ 1) {z : ι → R} {a : ι → A}
    (close : ∀ i, v (z i - algebraMap A R (a i)) < 1) (P : MvPolynomial ι A) :
    v (P.aeval z - algebraMap A R (P.eval a)) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simpa [add_sub_add_comm] using v.map_add_lt hP hQ
  | mul_X P i hP => simpa using v.map_mul_sub_mul_lt hP (close i) (integral _) (integral _)

theorem map_sub_lt_one_of_map_mul_sub_mul_lt_one {x y b c : R} (hy : v y ≤ 1) (hc : v c = 1)
    (hbc : v (b - c) < 1) (hxy : v (x * b - y * c) < 1) : v (x - y) < 1 := by
  have hb : v b = 1 := (v.map_eq_of_sub_lt (hbc.trans_eq hc.symm)).trans hc
  calc v (x - y) = v ((x - y) * b) := by simp [hb]
    _ = v (x * b - y * c - y * (b - c)) := by ring_nf
    _ < 1 := v.map_sub_lt hxy (by simpa using Right.mul_lt_one_of_le_of_lt hy hbc)

def higherUnits (v : Valuation K Γ) (r : Γ) : Subgroup Kˣ where
  carrier := {u | v u = 1 ∧ v (u - 1) ≤ r}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1, hb.1], ?_⟩
    calc v (↑(a * b) - 1) = v (a * (b - 1) + (a - 1)) := by simp [mul_sub]
      _ ≤ r := v.map_add_le (by simpa [ha.1] using hb.2) ha.2
  inv_mem' {a} ha := by
    refine ⟨by simp [ha.1], ?_⟩
    calc v (↑a⁻¹ - 1) = v ((1 - a) / a) := by simp [sub_div]
      _ ≤ r := by simpa [ha.1, v.map_sub_swap 1] using ha.2

theorem mem_higherUnits (v : Valuation K Γ) (lt : r < 1) {u : Kˣ} :
    u ∈ v.higherUnits r ↔ v (u - 1) ≤ r :=
  and_iff_right_of_imp fun close ↦ by simpa using v.map_one_add_of_lt (close.trans_lt lt)

theorem map_eq_one_of_pow_eq_one {n : ℕ} [NeZero n] {x : R} (hx : x ^ n = 1) : v x = 1 := by
  rw [← pow_eq_one_iff_left (NeZero.ne n), ← map_pow, hx, map_one]

theorem map_natCast_mul_le_map_sub (v : Valuation K Γ) {n : ℕ} {x y : K} (pow_eq : x ^ n = y ^ n)
    (ne : x ≠ y) : v n * v y ≤ v (x - y) := by
  obtain rfl | _ := eq_zero_or_neZero n
  · simp
  obtain rfl | hy := eq_or_ne y 0
  · simp
  have root : (x / y) ^ n = 1 := by simp [div_pow, pow_eq, hy]
  let ξ : v.integer := ⟨x / y, (v.map_eq_one_of_pow_eq_one root).le⟩
  have dvd : ξ - 1 ∣ n :=
    sub_one_dvd_natCast_of_pow_eq_one (Subtype.ext root)
      (Subtype.coe_ne_coe.1 (div_ne_one_of_ne ne))
  have far : v n ≤ v (x / y - 1) := (integer.integers v).le_of_dvd dvd
  rwa [div_sub_one hy, map_div₀, le_div_iff₀ (v.pos_iff.2 hy)] at far

theorem eq_of_pow_eq_pow_of_map_sub_lt_one (v : Valuation K Γ) {n : ℕ} (unit : v n = 1) {x y : K}
    (hy : 1 ≤ v y) (pow_eq : x ^ n = y ^ n) (close : v (x - y) < 1) : x = y := by
  by_contra ne
  have far : v y ≤ v (x - y) := by simpa [unit] using v.map_natCast_mul_le_map_sub pow_eq ne
  exact close.not_ge (hy.trans far)

theorem eq_of_pow_eq_one_of_map_sub_lt_one (v : Valuation K Γ) {n : ℕ} (unit : v n = 1) {ξ ζ : K}
    (hξ : ξ ^ n = 1) (hζ : ζ ^ n = 1) (close : v (ξ - ζ) < 1) : ξ = ζ :=
  have : NeZero n := ⟨fun zero ↦ by simp [zero] at unit⟩
  v.eq_of_pow_eq_pow_of_map_sub_lt_one unit (v.map_eq_one_of_pow_eq_one hζ).ge
    (by rw [hξ, hζ]) close

open Finset in
theorem exists_map_sub_pow_mul_le_of_isPrimitiveRoot (v : Valuation K Γ) {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (x : K) : ∃ i < n, v (x - ζ ^ i) * v n ≤ v (x ^ n - 1) := by
  have unit := v.map_eq_one_of_pow_eq_one hζ.pow_eq_one
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  obtain ⟨i, lt, nearest⟩ := (range (m + 1)).exists_min_image (fun i : ℕ ↦ v (x - ζ ^ i)) (by simp)
  have far (k : ℕ) : v (1 - ζ ^ k) ≤ v (x - ζ ^ k * ζ ^ i) := by
    have le : v (x - ζ ^ i) ≤ v (x - ζ ^ k * ζ ^ i) := by
      rw [← pow_add, pow_eq_pow_mod (k + i) hζ.pow_eq_one]
      exact nearest _ (mem_range.2 (Nat.mod_lt _ m.succ_pos))
    simpa [← one_sub_mul, unit] using v.map_sub_le le_rfl le
  have factor : x ^ (m + 1) - 1 = ∏ k ∈ range (m + 1), (x - ζ ^ k * ζ ^ i) := by
    simpa [Polynomial.eval_prod] using congr(($(X_pow_sub_C_eq_prod hζ m.succ_pos
      (α := ζ ^ i) (a := 1) (by rw [pow_right_comm, hζ.pow_eq_one, one_pow]))).eval x)
  refine ⟨i, mem_range.1 lt, ?_⟩
  calc v (x - ζ ^ i) * v (m + 1 : ℕ) = v (x - ζ ^ i) * ∏ k ∈ range m, v (1 - ζ ^ (k + 1)) := by
        simp [← map_prod, hζ.prod_one_sub_pow_eq_order]
    _ ≤ v (x - ζ ^ i) * ∏ k ∈ range m, v (x - ζ ^ (k + 1) * ζ ^ i) :=
        mul_le_mul_right (prod_le_prod' fun k _ ↦ far (k + 1)) _
    _ = v (x ^ (m + 1) - 1) := by simp [factor, prod_range_succ', mul_comm]

end Elements

end Valuation

theorem ValuationSubring.dvd_iff_valuation_le {K : Type*} [Field K] (O : ValuationSubring K)
    {a b : O} : a ∣ b ↔ O.valuation b ≤ O.valuation a := by
  simp [O.valuation_le_iff, dvd_iff_exists_eq_mul_left, Subtype.ext_iff, eq_comm]
