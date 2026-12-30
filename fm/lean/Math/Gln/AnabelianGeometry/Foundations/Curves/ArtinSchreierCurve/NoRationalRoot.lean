import Mathlib

namespace PadicSections
namespace G

open Polynomial

theorem ratFunc_intDegree_pow {K : Type} [Field K] {c : RatFunc K} (hc : c ≠ 0) (n : ℕ) :
    (c ^ n).intDegree = n * c.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hc) hc, ih]; push_cast; ring

theorem pow_sub_self_ne_polynomial_of_not_dvd {K : Type} [Field K] (p : ℕ) (hp : 2 ≤ p) (f : K[X])
    (hf0 : 0 < f.natDegree) (hfp : ¬ p ∣ f.natDegree) (c : RatFunc K) :
    c ^ p - c ≠ algebraMap K[X] (RatFunc K) f := by
  intro h
  set a := algebraMap K[X] (RatFunc K) f with ha
  have hfne : f ≠ 0 := by rintro rfl; simp at hf0
  have ha0 : a ≠ 0 := by
    rw [ha]; exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hfne
  have hadeg : a.intDegree = f.natDegree := RatFunc.intDegree_polynomial
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega), sub_zero] at h; exact ha0 h.symm
  have hcp0 : c ^ p ≠ 0 := pow_ne_zero _ hc0
  have hpow := ratFunc_intDegree_pow hc0 p
  have e1 : a + c = c ^ p := by rw [← h]; ring
  have e2 : c ^ p + -c = a := by rw [← h]; ring
  have h1 := RatFunc.intDegree_add_le hc0 (by rw [e1]; exact hcp0)
  rw [e1, hpow, hadeg] at h1
  have h2 := RatFunc.intDegree_add_le (neg_ne_zero.2 hc0) (by rw [e2]; exact ha0)
  rw [e2, hadeg, hpow, RatFunc.intDegree_neg] at h2
  set n := c.intDegree
  have hm : (0 : ℤ) < f.natDegree := by exact_mod_cast hf0
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
  rcases le_or_gt n 0 with hn | hn
  · have : (p : ℤ) * n ≤ n := by nlinarith
    rw [max_eq_right this] at h2
    omega
  · have hlt : n < (p : ℤ) * n := by nlinarith
    rw [max_eq_left hlt.le] at h2
    have h3 : (p : ℤ) * n ≤ f.natDegree := by
      rcases le_max_iff.1 h1 with h | h
      · exact h
      · exact absurd h (not_le.2 hlt)
    have heq : (f.natDegree : ℤ) = p * n := le_antisymm h2 h3
    apply hfp
    refine ⟨n.toNat, ?_⟩
    have : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.le
    exact_mod_cast (show (f.natDegree : ℤ) = p * n.toNat by rw [this]; exact heq)

end G
end PadicSections
