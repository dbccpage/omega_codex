import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem one_add_pow_prime_of_cast_eq_zero {R : Type*} [Ring R] (hp : (p : R) = 0) (a : R) :
    (1 + a) ^ p = 1 + a ^ p := by
  have hpr : p.Prime := Fact.out
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hpr.pos).symm⟩
  have hmid : ∀ i ∈ Finset.range n, a ^ (i + 1) * 1 ^ (p - (i + 1)) *
      ((p.choose (i + 1) : ℕ) : R) = 0 := by
    intro i hi
    have hi' : i + 1 < p := by
      have := Finset.mem_range.mp hi; omega
    obtain ⟨c, hc⟩ := hpr.dvd_choose_self (Nat.succ_ne_zero i) hi'
    rw [hc, Nat.cast_mul, hp, zero_mul, mul_zero]
  rw [add_comm, (Commute.one_right a).add_pow]
  rw [hn] at hmid ⊢
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero hmid]
  simp

theorem one_add_pow_prime_pow_of_cast_eq_zero {R : Type*} [Ring R] (hp : (p : R) = 0) (a : R) (k : ℕ) :
    (1 + a) ^ (p ^ k) = 1 + a ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, one_add_pow_prime_of_cast_eq_zero hp, ← pow_mul]

theorem charPIterateSubOne_holds : charPIterateSubOne p := by
  intro M _ A T ρ hpM hTA hρ hT k x hx
  let D : AddMonoid.End M := T - AddMonoidHom.id M
  have hDx : ∀ y, D y = T y - y := fun y => AddMonoidHom.sub_apply _ _ _
  have hpR : ((p : ℕ) : AddMonoid.End M) = 0 := by
    refine DFunLike.ext _ _ fun y => ?_
    rw [AddMonoid.End.natCast_apply]
    exact hpM y
  have hDA : ∀ y ∈ A, D y ∈ A := fun y hy => by rw [hDx]; exact A.sub_mem (hTA y hy) hy
  have hDn : ∀ n : ℕ, ∀ y ∈ A, (⇑D)^[n] y ∈ A ∧ ‖(⇑D)^[n] y‖ ≤ ρ ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => intro y hy; simp [hy]
    | succ n ih =>
      intro y hy
      obtain ⟨h1, h2⟩ := ih y hy
      rw [Function.iterate_succ_apply']
      refine ⟨hDA _ h1, ?_⟩
      calc ‖D ((⇑D)^[n] y)‖ ≤ ρ * ‖(⇑D)^[n] y‖ := by rw [hDx]; exact hT _ h1
        _ ≤ ρ * (ρ ^ n * ‖y‖) := mul_le_mul_of_nonneg_left h2 hρ
        _ = ρ ^ (n + 1) * ‖y‖ := by ring
  let T' : AddMonoid.End M := T
  have hTD : T' = 1 + D := by
    refine DFunLike.ext _ _ fun y => ?_
    show T y = y + D y
    rw [hDx]; abel
  have key : (⇑T)^[p ^ k] x - x = (⇑D)^[p ^ k] x := by
    have h : ((1 + D) ^ (p ^ k)) x = (1 + D ^ (p ^ k)) x := by rw [one_add_pow_prime_pow_of_cast_eq_zero hpR D k]
    rw [← hTD, AddMonoid.End.coe_pow] at h
    change (⇑T')^[p ^ k] x - x = _
    rw [h]
    show (1 + D ^ (p ^ k) : AddMonoid.End M) x - x = _
    have e1 : (1 + D ^ (p ^ k) : AddMonoid.End M) x = x + (D ^ (p ^ k)) x := rfl
    rw [e1, AddMonoid.End.coe_pow]
    abel
  rw [key]
  exact (hDn _ x hx).2

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
