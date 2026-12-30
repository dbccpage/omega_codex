import Mathlib

namespace PadicSections
namespace G

open Polynomial

theorem exists_hensel_lift_mod_ideal_pow {B : Type} [CommRing B] (I : Ideal B) (Q : B[X]) (b c : B)
    (h0 : Q.eval b ∈ I) (h1 : 1 - Q.derivative.eval b * c ∈ I) :
    ∀ N : ℕ, ∃ a : B, a - b ∈ I ∧ Q.eval a ∈ I ^ (N + 1) := by
  intro N
  induction N with
  | zero => exact ⟨b, by simp, by simpa using h0⟩
  | succ N ih =>
    obtain ⟨a, hab, ha⟩ := ih
    set e := Q.eval a with he
    have heI : e ∈ I := Ideal.pow_le_self (Nat.succ_ne_zero N) ha
    refine ⟨a - e * c, ?_, ?_⟩
    · have : a - e * c - b = (a - b) - e * c := by ring
      rw [this]; exact I.sub_mem hab (I.mul_mem_right c heI)
    · obtain ⟨q, hq⟩ := Q.binomExpansion a (-(e * c))
      have hd : Q.derivative.eval a - Q.derivative.eval b ∈ I := by
        obtain ⟨r, hr⟩ := Polynomial.sub_dvd_eval_sub a b Q.derivative
        rw [hr]; exact I.mul_mem_right r hab
      have h2 : 1 - Q.derivative.eval a * c ∈ I := by
        have : 1 - Q.derivative.eval a * c =
            (1 - Q.derivative.eval b * c) - (Q.derivative.eval a - Q.derivative.eval b) * c := by ring
        rw [this]; exact I.sub_mem h1 (I.mul_mem_right c hd)
      have hsum : Q.eval (a - e * c) = e * (1 - Q.derivative.eval a * c) + q * c ^ 2 * e * e := by
        rw [sub_eq_add_neg, hq]; ring
      rw [hsum]
      refine Ideal.add_mem _ ?_ ?_
      · rw [pow_succ]; exact Ideal.mul_mem_mul ha h2
      · have hee : e * e ∈ I ^ (N + 1 + 1) := by
          have : e * e ∈ I ^ (N + 1) * I := Ideal.mul_mem_mul ha heI
          rwa [← pow_succ] at this
        rw [mul_assoc]; exact Ideal.mul_mem_left _ _ hee

end G
end PadicSections
