import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.KuranishiAtP
open Polynomial IsLocalRing

theorem bIsUnit_add_mem {R : Type*} [CommRing R] [IsLocalRing R] {a x : R} (ha : IsUnit a)
    (hx : x ∈ maximalIdeal R) : IsUnit (a + x) := by
  by_contra h
  have h1 : a + x ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr h
  have h2 : a ∈ maximalIdeal R := by simpa using Ideal.sub_mem _ h1 hx
  exact ((IsLocalRing.mem_maximalIdeal _).mp h2) ha

theorem bEval_sub_mem {R : Type*} [CommRing R] [IsLocalRing R] (Q : R[X]) {x y : R}
    (h : x - y ∈ maximalIdeal R) : Q.eval x - Q.eval y ∈ maximalIdeal R := by
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub x y Q
  rw [hc]; exact Ideal.mul_mem_right _ _ h

theorem bHensel_nil {R : Type*} [CommRing R] [IsLocalRing R] (hN : IsNilpotent (maximalIdeal R))
    (Q : R[X]) (b0 : R) (h0 : Q.eval b0 ∈ maximalIdeal R) (h1 : IsUnit (Q.derivative.eval b0)) :
    ∃ b, Q.IsRoot b ∧ b - b0 ∈ maximalIdeal R := by
  obtain ⟨N, hN⟩ := hN
  have key : ∀ k : ℕ, ∃ b, Q.eval b ∈ maximalIdeal R ^ (k + 1) ∧ b - b0 ∈ maximalIdeal R := by
    intro k
    induction k with
    | zero => exact ⟨b0, by simpa using h0, by simp⟩
    | succ k ih =>
      obtain ⟨b, hb, hbm⟩ := ih
      have hu : IsUnit (Q.derivative.eval b) := by
        have := bIsUnit_add_mem h1 (bEval_sub_mem Q.derivative hbm)
        simpa using this
      obtain ⟨u, hu'⟩ := hu
      obtain ⟨z, hz⟩ := Polynomial.binomExpansion Q b (-(Q.eval b) * ↑u⁻¹)
      have hy : -(Q.eval b) * ↑u⁻¹ ∈ maximalIdeal R ^ (k + 1) :=
        Ideal.mul_mem_right _ _ (neg_mem hb)
      refine ⟨b + -(Q.eval b) * ↑u⁻¹, ?_, ?_⟩
      · rw [hz]
        have e : Q.eval b + Q.derivative.eval b * (-(Q.eval b) * ↑u⁻¹) = 0 := by
          rw [← hu']
          have : (↑u : R) * ↑u⁻¹ = 1 := u.mul_inv
          linear_combination (-(Q.eval b)) * this
        rw [e, zero_add]
        apply Ideal.mul_mem_left
        have : (-(Q.eval b) * ↑u⁻¹) ^ 2 ∈ maximalIdeal R ^ ((k + 1) + (k + 1)) := by
          rw [pow_two, pow_add]; exact Ideal.mul_mem_mul hy hy
        exact Ideal.pow_le_pow_right (by omega) this
      · have hy1 : -(Q.eval b) * ↑u⁻¹ ∈ maximalIdeal R := Ideal.pow_le_self (by omega) hy
        have := Ideal.add_mem _ hbm hy1
        convert this using 1; ring
  obtain ⟨b, hb, hbm⟩ := key N
  refine ⟨b, ?_, hbm⟩
  have : maximalIdeal R ^ (N + 1) = ⊥ := by
    rw [pow_succ, hN, Ideal.zero_eq_bot, Ideal.bot_mul]
  rw [this, Ideal.mem_bot] at hb
  exact hb

theorem bHensel_unique {R : Type*} [CommRing R] [IsLocalRing R] (Q : R[X]) {b b' : R}
    (hb : Q.IsRoot b) (hb' : Q.IsRoot b') (hm : b' - b ∈ maximalIdeal R)
    (hu : IsUnit (Q.derivative.eval b)) : b = b' := by
  obtain ⟨z, hz⟩ := Polynomial.binomExpansion Q b (b' - b)
  rw [add_sub_cancel] at hz
  rw [hb'.eq_zero, hb.eq_zero, zero_add] at hz
  have hu2 : IsUnit (Q.derivative.eval b + z * (b' - b)) :=
    bIsUnit_add_mem hu (Ideal.mul_mem_left _ _ hm)
  have e : (b' - b) * (Q.derivative.eval b + z * (b' - b)) = 0 := by
    linear_combination -hz
  have := (hu2.mul_left_eq_zero).mp e
  exact (sub_eq_zero.mp this).symm

end ArtinAllFieldsProofs.KuranishiAtP
