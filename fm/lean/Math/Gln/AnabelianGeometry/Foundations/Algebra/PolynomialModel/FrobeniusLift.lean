import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial

section
variable {R : Type} [CommRing R]

theorem polynomial_contract_add (q : ℕ) (hq : q ≠ 0) (f g : R[X]) :
    contract q (f + g) = contract q f + contract q g := by
  ext n; simp [coeff_contract hq]

theorem contract_mono (q : ℕ) (hq : q ≠ 0) (n : ℕ) (a : R) (P : R[X]) :
    contract q (monomial (n * q) a * P) = monomial n a * contract q P := by
  ext m
  rw [coeff_contract hq, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, mul_assoc, mul_assoc,
    coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul', coeff_contract hq]
  have hq' : 0 < q := Nat.pos_of_ne_zero hq
  by_cases h : n ≤ m
  · have h2 : n * q ≤ m * q := Nat.mul_le_mul_right q h
    rw [if_pos h, if_pos h2, Nat.sub_mul]
  · have h2 : ¬ n * q ≤ m * q := fun h2 => h (Nat.le_of_mul_le_mul_right h2 hq')
    rw [if_neg h, if_neg h2]

theorem contract_expand_mul₂ (q : ℕ) (hq : q ≠ 0) (G P : R[X]) :
    contract q (expand R q G * P) = G * contract q P := by
  induction G using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, add_mul, polynomial_contract_add q hq, hf, hg, add_mul]
  | monomial n a => rw [expand_monomial, contract_mono q hq]

theorem contract_C_mul (q : ℕ) (hq : q ≠ 0) (a : R) (P : R[X]) :
    contract q (C a * P) = C a * contract q P := by
  ext m; simp [coeff_contract hq, coeff_C_mul]

theorem polynomial_map_contract {S : Type} [CommRing S] (φ : R →+* S) (q : ℕ) (hq : q ≠ 0) (P : R[X]) :
    (contract q P).map φ = contract q (P.map φ) := by
  ext m; simp [coeff_contract hq, coeff_map]

theorem natDegree_contract (q : ℕ) (hq : q ≠ 0) (P : R[X]) (D : ℕ) (hP : P.natDegree ≤ D) :
    (contract q P).natDegree ≤ D / q := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_contract hq]
  apply coeff_eq_zero_of_natDegree_lt
  have := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hq)).mp hN
  omega

theorem mem_degreeLT_succ_iff_natDegree_le (P : R[X]) (D : ℕ) : P ∈ degreeLT R (D + 1) ↔ P.natDegree ≤ D := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero, natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h N hN; exact h N (by omega)
  · intro h N hN; exact h N (by omega)

end

end Hzk
end G
end PadicSections

namespace PadicSections
namespace G
namespace Hzk

open Polynomial

section
variable {R : Type} [CommRing R]

theorem frob_lin (p f : ℕ) (hp : p.Prime) (hf : 1 ≤ f) (a : R) (ha : a ^ (p ^ f) = a) :
    (p : R[X]) ∣ (X - C a) ^ (p ^ f) - expand R (p ^ f) (X - C a) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (X : R[X]) (C (-a)) f
  have hXa : X - C a = X + C (-a) := by rw [C_neg, sub_eq_add_neg]
  rw [hXa, hr, map_add, expand_X, expand_C]
  have e : X ^ p ^ f + C (-a) ^ p ^ f + (p : R[X]) * X * C (-a) * r - (X ^ p ^ f + C (-a)) =
      C ((-a) ^ (p ^ f) + a) + (p : R[X]) * (X * C (-a) * r) := by
    simp only [map_pow, map_add, map_neg]; ring
  rw [e]
  refine dvd_add ?_ (dvd_mul_right _ _)
  rcases hp.eq_two_or_odd' with h2 | hodd
  · subst h2
    have hev : Even (2 ^ f) := (Nat.even_pow' (by omega)).mpr even_two
    rw [hev.neg_pow, ha, ← two_mul, C_mul]
    exact ⟨C a, by rw [show (C (2 : R) : R[X]) = 2 from by simp [map_ofNat]]; norm_num⟩
  · have ho : Odd (p ^ f) := hodd.pow
    rw [ho.neg_pow, ha, neg_add_cancel, C_0]
    exact dvd_zero _

theorem dvd_mul_pow_sub_expand_for_frobenius (q : ℕ) (n : R[X]) (F G : R[X]) (hF : n ∣ F ^ q - expand R q F)
    (hG : n ∣ G ^ q - expand R q G) : n ∣ (F * G) ^ q - expand R q (F * G) := by
  have e : (F * G) ^ q - expand R q (F * G) =
      F ^ q * (G ^ q - expand R q G) + expand R q G * (F ^ q - expand R q F) := by
    rw [mul_pow, map_mul]; ring
  rw [e]; exact dvd_add (dvd_mul_of_dvd_right hG _) (dvd_mul_of_dvd_right hF _)

theorem dvd_pow_pow_sub_expand_for_frobenius (q : ℕ) (n : R[X]) (F : R[X]) (hF : n ∣ F ^ q - expand R q F) (m : ℕ) :
    n ∣ (F ^ m) ^ q - expand R q (F ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; exact dvd_mul_pow_sub_expand_for_frobenius q n _ _ ih hF

theorem dvd_X_pow_sub_expand_for_frobenius (q : ℕ) (n : R[X]) : n ∣ (X : R[X]) ^ q - expand R q X := by
  rw [expand_X, sub_self]; exact dvd_zero _

theorem frobenius_prime_pow_dvd_pow_sub_expand_pow (p f m : ℕ) (F : R[X]) (hF : (p : R[X]) ∣ F ^ (p ^ f) - expand R (p ^ f) F) :
    (p : R[X]) ^ (f * m + 1) ∣ F ^ ((p ^ f) ^ (m + 1)) - expand R (p ^ f) (F ^ ((p ^ f) ^ m)) := by
  have h := dvd_sub_pow_of_dvd_sub hF (f * m)
  have e1 : (p ^ f) ^ (m + 1) = p ^ f * p ^ (f * m) := by rw [pow_succ, ← pow_mul, mul_comm]
  have e2 : (p ^ f) ^ m = p ^ (f * m) := by rw [← pow_mul]
  rw [e1, e2, pow_mul, map_pow]
  exact_mod_cast h

end

end Hzk
end G
end PadicSections
