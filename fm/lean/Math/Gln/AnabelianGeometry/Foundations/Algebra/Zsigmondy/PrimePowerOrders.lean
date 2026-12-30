import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.Zsigmondy.Statement

namespace PadicSections
namespace G

open Finset

private lemma lt_geom_sum {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) :
    n < ∑ i ∈ range n, q ^ i := by
  have h := Finset.sum_lt_sum (s := range n) (f := fun _ => 1) (g := fun i => q ^ i)
    (fun i _ => Nat.one_le_pow _ _ (by omega)) ⟨1, by simp; omega, by simp; omega⟩
  simpa using h

private lemma nat_geom_sum_mul_sub_one {q n : ℕ} (hq : 1 ≤ q) :
    (∑ i ∈ range n, q ^ i) * (q - 1) = q ^ n - 1 := by
  have h := geom_sum_mul (q : ℤ) n
  have h1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
  zify [hq, h1]
  exact_mod_cast h

private lemma not_four_dvd_sq_add_one (m : ℕ) : ¬ 4 ∣ m ^ 2 + 1 := by
  intro h
  have h' : ((m ^ 2 + 1 : ℕ) : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at h'
  generalize (m : ZMod 4) = a at h'
  revert a h'
  decide

private lemma not_sq_dvd_geom_sum_of_odd {r q : ℕ} [hr : Fact r.Prime] (hodd : Odd r) (hq : 2 ≤ q) :
    ¬ r ^ 2 ∣ ∑ i ∈ range r, q ^ i := by
  intro h
  have hg := nat_geom_sum_mul_sub_one (q := q) (n := r) (by omega)
  have hP0 : (∑ i ∈ range r, q ^ i) ≠ 0 := by
    have := lt_geom_sum hq hr.out.two_le; omega
  have hrP : r ∣ ∑ i ∈ range r, q ^ i := (dvd_pow_self r two_ne_zero).trans h
  have hr1 : r ∣ q - 1 := by
    have hd : r ∣ q ^ r - 1 := hg ▸ hrP.mul_right _
    have hz : ((q ^ r - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    have h1 : 1 ≤ q ^ r := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub h1, Nat.cast_pow, ZMod.pow_card, Nat.cast_one] at hz
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    exact hz
  have hrq : ¬ r ∣ q := by
    intro hq'
    have : r ∣ q - (q - 1) := Nat.dvd_sub hq' hr1
    rw [show q - (q - 1) = 1 by omega] at this
    exact hr.out.one_lt.ne' (Nat.dvd_one.1 this)
  have hlte := padicValNat.pow_sub_pow (p := r) (x := q) (y := 1) hodd (by omega)
    (by simpa using hr1) hrq (n := r) hr.out.ne_zero
  rw [one_pow, ← hg, padicValNat.mul hP0 (by omega), padicValNat_self] at hlte
  have h2 : 2 ≤ padicValNat r (∑ i ∈ range r, q ^ i) := (padicValNat_dvd_iff_le hP0).1 h
  omega

end G
end PadicSections

namespace PadicSections
namespace G

open Finset

private lemma not_prime_sq_dvd_geom_sum {r q : ℕ} (hr : r.Prime) (hq : 2 ≤ q)
    (h2 : r = 2 → ∃ m, q = m ^ 2) : ¬ r ^ 2 ∣ ∑ i ∈ range r, q ^ i := by
  have := Fact.mk hr
  rcases hr.eq_two_or_odd' with h | h
  · obtain ⟨m, rfl⟩ := h2 h
    subst h
    simpa [Finset.sum_range_succ, add_comm] using not_four_dvd_sq_add_one m
  · exact not_sq_dvd_geom_sum_of_odd h hq

private lemma exists_prime_dvd_geom_sum_ne {r q : ℕ} (hr : r.Prime) (hq : 2 ≤ q)
    (h2 : r = 2 → ∃ m, q = m ^ 2) :
    ∃ s, s.Prime ∧ s ∣ ∑ i ∈ range r, q ^ i ∧ s ≠ r := by
  by_contra hne
  push Not at hne
  have hgt := lt_geom_sum hq hr.two_le
  have hP := Nat.eq_prime_pow_of_unique_prime_dvd (n := ∑ i ∈ range r, q ^ i) (p := r)
    (by omega) (fun hd hdv => hne _ hd hdv)
  set L := (∑ i ∈ range r, q ^ i).primeFactorsList.length
  rcases Nat.lt_or_ge L 2 with hL | hL
  · have h1 : r ^ L ≤ r ^ 1 := Nat.pow_le_pow_right hr.pos (by omega)
    rw [pow_one] at h1
    rw [hP] at hgt
    exact absurd hgt (not_lt.2 h1)
  · exact not_prime_sq_dvd_geom_sum hr hq h2 (hP ▸ pow_dvd_pow r hL)

theorem existsPrimeOrderOfEqPrimePow_holds : PadicSections.G.ExistsPrimeOrderOfEqPrimePow := by
  intro p r₀ k hp hr₀ hk
  have := Fact.mk hr₀
  set q := p ^ r₀ ^ (k - 1) with hqdef
  have hq : 2 ≤ q := le_trans hp (Nat.le_self_pow (pow_ne_zero _ hr₀.ne_zero) p)
  have h2 : r₀ = 2 → ∃ m, q = m ^ 2 := by
    intro h
    refine ⟨p ^ r₀ ^ (k - 2), ?_⟩
    rw [hqdef, ← pow_mul, h, ← pow_succ, show k - 2 + 1 = k - 1 by omega]
  obtain ⟨r, hr, hdvd, hne⟩ := exists_prime_dvd_geom_sum_ne hr₀ hq h2
  have := Fact.mk hr
  refine ⟨r, hr, ?_⟩
  have hz : ((∑ i ∈ range r₀, q ^ i : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  push_cast at hz
  have hg := geom_sum_mul ((q : ZMod r)) r₀
  rw [hz, zero_mul, eq_comm, sub_eq_zero] at hg
  have hqc : ((q : ℕ) : ZMod r) = (p : ZMod r) ^ r₀ ^ (k - 1) := by simp [hqdef]
  have hk1 : k = (k - 1) + 1 := by omega
  rw [hk1]
  apply orderOf_eq_prime_pow
  · intro h1
    rw [← hqc] at h1
    rw [h1] at hz
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hz
    have : r ∣ r₀ := (ZMod.natCast_eq_zero_iff _ _).1 hz
    exact hne ((Nat.prime_dvd_prime_iff_eq hr hr₀).1 this)
  · rw [pow_succ, pow_mul, ← hqc, hg]

end G
end PadicSections
