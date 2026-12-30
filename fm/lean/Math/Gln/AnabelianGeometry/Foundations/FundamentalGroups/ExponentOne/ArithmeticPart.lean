import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.Reduction
import Gln.AnabelianGeometry.Foundations.Algebra.Zsigmondy.PrimePowerOrders

namespace PadicSections
namespace G

private lemma prime_pow_dvd_of_pow_add_dvd_mul {q D j x : ℕ} (hq : q.Prime) (hD : 0 < D)
    (h : q ^ (j + D) ∣ D * x) : q ^ j ∣ x := by
  obtain ⟨v, D', hD', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hD.ne' q hq.one_lt.ne'
  have hD'0 : 0 < D' := Nat.pos_of_ne_zero (by rintro rfl; simp at hD)
  have hv : v < q ^ v * D' := by
    have h1 : v < q ^ v := Nat.lt_pow_self hq.one_lt
    have h2 : q ^ v ≤ q ^ v * D' := Nat.le_mul_of_pos_right _ hD'0
    omega
  have hsplit : q ^ (j + q ^ v * D') = q ^ v * q ^ (j + q ^ v * D' - v) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, mul_assoc] at h
  have h3 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos v) h
  have hc : (q ^ (j + q ^ v * D' - v)).Coprime D' :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).2 hD')
  have h4 := hc.dvd_of_dvd_mul_left h3
  exact (pow_dvd_pow q (by omega)).trans h4

private lemma prime_pow_lt_of_orderOf_eq {p r k q : ℕ} (hr : r.Prime) (hq : q.Prime) (hk : 1 ≤ k)
    (h : orderOf (p : ZMod r) = q ^ k) : q ^ k < r := by
  have := Fact.mk hr
  by_cases h0 : (p : ZMod r) = 0
  · rw [h0] at h
    have : orderOf (0 : ZMod r) = 0 := by
      rw [orderOf_eq_zero_iff']
      intro n hn
      simp [zero_pow hn.ne']
    rw [this] at h
    exact absurd h.symm (pow_ne_zero _ hq.ne_zero)
  · have hd := ZMod.orderOf_dvd_card_sub_one h0
    rw [h] at hd
    have hr2 := hr.two_le
    have := Nat.le_of_dvd (by omega) hd
    omega

private lemma apply_prime_pow_eq_one (p : ℕ) (hp : 2 ≤ p) (a : ProfiniteInteger) (D : ℕ) (hD : 0 < D) (N : ℕ)
    (hN : ∀ r : ℕ, r.Prime → N < r →
      ∀ n : ℕ+, (n : ℕ) = orderOf (p : ZMod r) → (D : ZMod n) * (a.1 n - 1) = 0)
    (q j : ℕ) (hq : q.Prime) : a.1 ⟨q ^ j, pow_pos hq.pos j⟩ = 1 := by
  set k := j + D + N + 1
  obtain ⟨r, hr, hord⟩ := existsPrimeOrderOfEqPrimePow_holds p q k hp hq (by omega)
  have hlt := prime_pow_lt_of_orderOf_eq hr hq (by omega) hord
  have hNk : N < q ^ k := by
    have h1 : N < q ^ N := Nat.lt_pow_self hq.one_lt
    have h2 : q ^ N ≤ q ^ k := Nat.pow_le_pow_right hq.pos (by omega)
    omega
  set n : ℕ+ := ⟨q ^ k, pow_pos hq.pos k⟩ with hn
  have hE := hN r hr (by omega) n hord.symm
  set y := a.1 n - 1 with hy
  have hyv : ((y.val : ℕ) : ZMod n) = y := ZMod.natCast_zmod_val y
  rw [← hyv, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hE
  have hdiv : q ^ (j + D) ∣ D * y.val :=
    (pow_dvd_pow q (by omega)).trans hE
  have hj := prime_pow_dvd_of_pow_add_dvd_mul hq hD hdiv
  have hmn : ((⟨q ^ j, pow_pos hq.pos j⟩ : ℕ+) : ℕ) ∣ (n : ℕ) := pow_dvd_pow q (by omega)
  have hc := a.2 _ n hmn
  rw [← hc]
  have : ZMod.castHom hmn (ZMod (q ^ j)) y = 0 := by
    rw [← hyv, map_natCast, ZMod.natCast_eq_zero_iff]; exact hj
  rw [hy, map_sub, map_one, sub_eq_zero] at this
  exact this

theorem exponentEqOneOfCongruence_holds : ExponentEqOneOfCongruence := by
  intro p hp a ⟨D, hD, N, hN⟩ n
  set x := (a.1 n - 1).val with hx
  have hxv : ((x : ℕ) : ZMod n) = a.1 n - 1 := ZMod.natCast_zmod_val _
  suffices hnd : (n : ℕ) ∣ x by
    rw [← sub_eq_zero, ← hxv, ZMod.natCast_eq_zero_iff]; exact hnd
  rcases Nat.eq_zero_or_pos x with h0 | hxpos
  · rw [h0]; exact dvd_zero _
  rw [← Nat.factorization_prime_le_iff_dvd n.ne_zero hxpos.ne']
  intro q hq
  set e := (n : ℕ).factorization q
  have hm : ((⟨q ^ e, pow_pos hq.pos e⟩ : ℕ+) : ℕ) ∣ (n : ℕ) := Nat.ordProj_dvd _ _
  have h1 := apply_prime_pow_eq_one p hp a D hD N hN q e hq
  have hc := a.2 _ n hm
  rw [h1] at hc
  have h2 : ZMod.castHom hm (ZMod ((⟨q ^ e, pow_pos hq.pos e⟩ : ℕ+) : ℕ)) (a.1 n - 1) = 0 := by
    rw [map_sub, map_one]; exact sub_eq_zero.2 hc
  rw [← hxv, map_natCast, ZMod.natCast_eq_zero_iff] at h2
  exact (hq.pow_dvd_iff_le_factorization hxpos.ne').1 h2

end G
end PadicSections
