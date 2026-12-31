import Mathlib

namespace PadicSections
namespace G

open Polynomial Finset

theorem isUnit_natCast_of_not_dvd_char {A : Type} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (n : ℕ) (h0 : ¬ p ∣ n) : IsUnit (n : A) := by
  have hz : (n : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hu : IsUnit (n : ZMod p) := hz.isUnit
  simpa using hu.map (ZMod.castHom (dvd_refl p) A)

theorem coeff_pow_mul_derivative_eq_zero {A : Type} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (K : A[X]) (m : ℕ) (hm : m + 1 < p) : (K ^ m * derivative K).coeff (p - 1) = 0 := by
  have hu : IsUnit ((m + 1 : ℕ) : A) := by
    apply isUnit_natCast_of_not_dvd_char p
    intro hd
    have := Nat.le_of_dvd (Nat.succ_pos m) hd
    omega
  have hder : derivative (K ^ (m + 1)) = C ((m + 1 : ℕ) : A) * (K ^ m * derivative K) := by
    rw [derivative_pow_succ]; push_cast; ring
  have hc : (derivative (K ^ (m + 1))).coeff (p - 1) = 0 := by
    rw [coeff_derivative]
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le
    have : ((p - 1 : ℕ) : A) + 1 = 0 := by
      rw [← Nat.cast_add_one, hp1, CharP.cast_eq_zero]
    rw [this, mul_zero]
  rw [hder, coeff_C_mul] at hc
  exact (hu.mul_right_eq_zero).mp hc

theorem coeff_pow_mul_derivative_eq_coeff_one_pow {A : Type} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (G : A[X]) : (G ^ (p - 1) * derivative G).coeff (p - 1) = (G.coeff 1) ^ p := by
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  set a := G.coeff 0 with ha
  set K := G - C a with hK
  have hG : G = K + C a := by rw [hK]; ring
  have hdK : derivative G = derivative K := by rw [hG, derivative_add, derivative_C, add_zero]
  have hK0 : K.coeff 0 = 0 := by rw [hK, coeff_sub, coeff_C_zero, ha, sub_self]
  obtain ⟨H, hH⟩ : X ∣ K := X_dvd_iff.mpr hK0
  have hK1 : K.coeff 1 = G.coeff 1 := by rw [hK, coeff_sub, coeff_C]; simp
  have hH0 : H.coeff 0 = G.coeff 1 := by rw [← hK1, hH, coeff_X_mul]
  rw [← hK1, hdK, hG, add_pow, Finset.sum_mul, finsetSum_coeff, Finset.sum_range_succ]
  have hlow : ∀ m ∈ range (p - 1),
      (K ^ m * C a ^ (p - 1 - m) * ((p - 1).choose m : A[X]) * derivative K).coeff (p - 1) = 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    have : K ^ m * C a ^ (p - 1 - m) * ((p - 1).choose m : A[X]) * derivative K =
        C (a ^ (p - 1 - m) * ((p - 1).choose m : A)) * (K ^ m * derivative K) := by
      simp only [map_mul, map_pow, map_natCast]; ring
    rw [this, coeff_C_mul, coeff_pow_mul_derivative_eq_zero p K m (by omega), mul_zero]
  rw [Finset.sum_eq_zero hlow, zero_add, Nat.sub_self, pow_zero, Nat.choose_self,
    Nat.cast_one, mul_one, mul_one]
  have hX : K ^ (p - 1) * derivative K = (H ^ (p - 1) * derivative K) * X ^ (p - 1) := by
    rw [hH, mul_pow]; ring
  rw [hX]
  have := coeff_mul_X_pow (H ^ (p - 1) * derivative K) (p - 1) 0
  rw [zero_add] at this
  rw [this, mul_coeff_zero, coeff_zero_eq_eval_zero (H ^ (p - 1)), eval_pow,
    ← coeff_zero_eq_eval_zero, hH0, coeff_derivative]
  simp only [zero_add, Nat.cast_zero, mul_one, hK1]
  rw [← pow_succ, hp1]

end G
end PadicSections
