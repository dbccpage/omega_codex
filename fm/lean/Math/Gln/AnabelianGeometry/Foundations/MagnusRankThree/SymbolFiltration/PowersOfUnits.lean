import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolFiltration.WeightArithmetic

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration MagnusFiltration.SurfaceWeightFiltration

theorem one_add_pow_quadratic_remainder_succ {R : Type} [Ring R] (B T : R) (k c : ℕ) :
    T * (1 + B) - 1 - ((k : R) + 1) * B - ((c : R) + k) * (B * B) =
      (T - 1 - (k : R) * B - (c : R) * (B * B)) + (T - 1 - (k : R) * B - (c : R) * (B * B)) * B +
        (c : R) * (B * B * B) := by
  have h1 : (k : R) * B * B = (k : R) * (B * B) := by rw [mul_assoc]
  have h2 : (c : R) * (B * B) * B = (c : R) * (B * B * B) := by rw [mul_assoc]
  noncomm_ring

theorem one_add_pow_sub_quadratic_mem_weightIdeal {p g w n a : ℕ} {B : SurfaceWordRing p g w n} (hB : B ∈ J p g w n a) (k : ℕ) :
    (1 + B) ^ k - 1 - (k : SurfaceWordRing p g w n) * B - ((k.choose 2 : ℕ) : SurfaceWordRing p g w n) * (B * B) ∈
      J p g w n (a + a + a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : (k + 1).choose 2 = k.choose 2 + k := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [pow_succ, hc]
    push_cast
    rw [one_add_pow_quadratic_remainder_succ B ((1 + B) ^ k) k (k.choose 2)]
    refine add_mem (add_mem ih (mul_right_mem ih B)) ?_
    exact mul_left_mem _ (mul_mem (mul_mem hB hB) hB)

theorem one_add_pow_prime_sub_mem {p g w n a t : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {B : SurfaceWordRing p g w n}
    (hB : B ∈ J p g w n a) (h1 : t ≤ a + a + 1) (h2 : t ≤ a + a + a) :
    (1 + B) ^ p - 1 - (p : SurfaceWordRing p g w n) * B ∈ J p g w n t := by
  have hq := one_add_pow_sub_quadratic_mem_weightIdeal hB p
  obtain ⟨q, hq'⟩ := (Fact.out : p.Prime).dvd_choose_self (k := 2) (by norm_num) (by omega)
  have hc : ((p.choose 2 : ℕ) : SurfaceWordRing p g w n) * (B * B) ∈ J p g w n (1 + (a + a)) := by
    rw [hq', Nat.cast_mul, mul_assoc]
    exact mul_mem (p_mem p g w n) (mul_left_mem _ (mul_mem hB hB))
  have e : (1 + B) ^ p - 1 - (p : SurfaceWordRing p g w n) * B =
      ((1 + B) ^ p - 1 - (p : SurfaceWordRing p g w n) * B - ((p.choose 2 : ℕ) : SurfaceWordRing p g w n) * (B * B)) +
        ((p.choose 2 : ℕ) : SurfaceWordRing p g w n) * (B * B) := by abel
  rw [e]
  exact add_mem (anti h2 hq) (anti (by omega) hc)

theorem one_add_pow_prime_pow_sub_mem_weightIdeal {p g w n r : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hwr : r + 1 ≤ w)
    {A : SurfaceWordRing p g w n} (hA : A ∈ J p g w n w) :
    ∀ e, (1 + A) ^ (p ^ e) - 1 - (p : SurfaceWordRing p g w n) ^ e * A ∈ J p g w n (e + w + r + 1) := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    have hB : (1 + A) ^ (p ^ e) - 1 ∈ J p g w n (e + w) := by
      have e1 : (1 + A) ^ (p ^ e) - 1 = ((1 + A) ^ (p ^ e) - 1 - (p : SurfaceWordRing p g w n) ^ e * A) +
          (p : SurfaceWordRing p g w n) ^ e * A := by abel
      rw [e1]
      exact add_mem (anti (by omega) ih) (pow_mul_mem_weightIdeal e hA)
    have h1 := one_add_pow_prime_sub_mem (t := e + 1 + w + r + 1) hp hB (by omega) (by omega)
    have e' : (1 + A) ^ (p ^ (e + 1)) = (1 + ((1 + A) ^ (p ^ e) - 1)) ^ p := by
      rw [pow_succ, pow_mul, add_sub_cancel]
    rw [e', pow_succ']
    have e2 : (1 + ((1 + A) ^ (p ^ e) - 1)) ^ p - 1 - (p : SurfaceWordRing p g w n) * (p : SurfaceWordRing p g w n) ^ e * A =
        ((1 + ((1 + A) ^ (p ^ e) - 1)) ^ p - 1 - (p : SurfaceWordRing p g w n) * ((1 + A) ^ (p ^ e) - 1)) +
          (p : SurfaceWordRing p g w n) * ((1 + A) ^ (p ^ e) - 1 - (p : SurfaceWordRing p g w n) ^ e * A) := by
      rw [add_sub_cancel]
      generalize (1 + A) ^ (p ^ e) = X
      generalize X ^ p = Y
      noncomm_ring
    rw [e2]
    exact add_mem h1 (anti (by omega) (mul_mem (p_mem p g w n) ih))

theorem one_add_pow_prime_pow_mul_sub_mem_weightIdeal {p g w n r : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hwr : r + 1 ≤ w)
    {A : SurfaceWordRing p g w n} (hA : A ∈ J p g w n w) (e ν : ℕ) :
    (1 + A) ^ (p ^ e * ν) - 1 - (ν : SurfaceWordRing p g w n) * ((p : SurfaceWordRing p g w n) ^ e * A) ∈
      J p g w n (e + w + r) := by
  have ih := one_add_pow_prime_pow_sub_mem_weightIdeal (r := r) hp hwr hA e
  have hB : (1 + A) ^ (p ^ e) - 1 ∈ J p g w n (e + w) := by
    have e1 : (1 + A) ^ (p ^ e) - 1 = ((1 + A) ^ (p ^ e) - 1 - (p : SurfaceWordRing p g w n) ^ e * A) +
        (p : SurfaceWordRing p g w n) ^ e * A := by abel
    rw [e1]
    exact add_mem (anti (by omega) ih) (pow_mul_mem_weightIdeal e hA)
  have hq := one_add_pow_sub_quadratic_mem_weightIdeal hB ν
  have hc : ((ν.choose 2 : ℕ) : SurfaceWordRing p g w n) * (((1 + A) ^ (p ^ e) - 1) * ((1 + A) ^ (p ^ e) - 1)) ∈
      J p g w n (e + w + (e + w)) := mul_left_mem _ (mul_mem hB hB)
  have e' : (1 + A) ^ (p ^ e * ν) = (1 + ((1 + A) ^ (p ^ e) - 1)) ^ ν := by
    rw [pow_mul, add_sub_cancel]
  rw [e']
  have e2 : (1 + ((1 + A) ^ (p ^ e) - 1)) ^ ν - 1 - (ν : SurfaceWordRing p g w n) * ((p : SurfaceWordRing p g w n) ^ e * A) =
      ((1 + ((1 + A) ^ (p ^ e) - 1)) ^ ν - 1 - (ν : SurfaceWordRing p g w n) * ((1 + A) ^ (p ^ e) - 1) -
        ((ν.choose 2 : ℕ) : SurfaceWordRing p g w n) * (((1 + A) ^ (p ^ e) - 1) * ((1 + A) ^ (p ^ e) - 1))) +
      ((ν.choose 2 : ℕ) : SurfaceWordRing p g w n) * (((1 + A) ^ (p ^ e) - 1) * ((1 + A) ^ (p ^ e) - 1)) +
      (ν : SurfaceWordRing p g w n) * ((1 + A) ^ (p ^ e) - 1 - (p : SurfaceWordRing p g w n) ^ e * A) := by
    rw [add_sub_cancel]
    generalize (1 + A) ^ (p ^ e) = X
    generalize X ^ ν = Y
    noncomm_ring
  rw [e2]
  exact add_mem (add_mem (anti (by omega) hq) (anti (by omega) hc))
    (anti (by omega) (mul_left_mem _ ih))

end MagnusRankThree
end PadicSections
