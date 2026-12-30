import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.RootMap
namespace PadicSections.G.LocalCurveModels
section
variable {C : Type} [Field C] {B : Type} [Field B] {l : ℕ} [Fact l.Prime] [CharP B l]

theorem eq_of_pow_prime_pow_eq {b c : B} (n : ℕ) (h : b ^ l ^ n = c ^ l ^ n) : b = c := by
  have e := sub_pow_char_pow b c (p := l) (n := n)
  rw [h, sub_self] at e
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) |>.mp e)

theorem isPowerPeriodic_add {z w : B} (h : IsPowerPeriodic l z) (h' : IsPowerPeriodic l w) : IsPowerPeriodic l (z + w) := by
  obtain ⟨F, hF, e, e'⟩ := exists_common_period_of_isPowerPeriodic h h'
  exact ⟨F, hF, by rw [add_pow_char_pow, e, e']⟩

theorem isPowerPeriodic_mul {R : Type} [CommMonoid R] {z w : R} (h : IsPowerPeriodic l z) (h' : IsPowerPeriodic l w) :
    IsPowerPeriodic l (z * w) := by
  obtain ⟨F, hF, e, e'⟩ := exists_common_period_of_isPowerPeriodic h h'
  exact ⟨F, hF, by rw [mul_pow, e, e']⟩

theorem isPowerPeriodic_one {R : Type} [Monoid R] : IsPowerPeriodic l (1 : R) := ⟨1, one_pos, one_pow _⟩

theorem isPowerPeriodic_zero {R : Type} [MonoidWithZero R] [NoZeroDivisors R] : IsPowerPeriodic l (0 : R) :=
  ⟨1, one_pos, zero_pow (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)⟩

theorem isPowerPeriodic_map (sh : B →*₀ C) {z : B} (h : IsPowerPeriodic l z) : IsPowerPeriodic l (sh z) := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, hf, by rw [← map_pow, e]⟩

theorem eq_of_pow_pow_eq_of_fixed {R : Type} [Monoid R] {u v : R} {F : ℕ} (hF : 0 < F) (hu : u ^ l ^ F = u) (hv : v ^ l ^ F = v)
    (n : ℕ) (h : u ^ l ^ n = v ^ l ^ n) : u = v := by
  have hn : n ≤ F * n := Nat.le_mul_of_pos_left n hF
  have e : l ^ (F * n) = l ^ n * l ^ (F * n - n) := by rw [← pow_add, Nat.add_sub_cancel' hn]
  rw [← pow_pow_mul_eq_self_of_pow_pow_eq_self₇ hu n, ← pow_pow_mul_eq_self_of_pow_pow_eq_self₇ hv n, e, pow_mul, pow_mul, h]

theorem perfectRootMap_iterate_pow_pow_eq_self (hp : Function.Surjective fun a : B => a ^ l) {z : B} {F : ℕ} (hz : z ^ l ^ F = z) (n : ℕ) :
    ((PerfectRootMap hp)^[n] z) ^ l ^ F = (PerfectRootMap hp)^[n] z := by
  apply eq_of_pow_prime_pow_eq n
  rw [← pow_mul, mul_comm, pow_mul, perfectRootMap_iterate_pow, hz]

variable (sh : B →*₀ C) (hp : Function.Surjective fun a : B => a ^ l)
  (hsys : ∀ ξ : ℕ → C, (∀ n, ξ (n + 1) ^ l = ξ n) → ∃! a : B, ∀ n b, b ^ l ^ n = a → sh b = ξ n)
include hp hsys

theorem eq_of_isPowerPeriodic_of_sharp_eq {z z' : B} (h : IsPowerPeriodic l z) (h' : IsPowerPeriodic l z') (hs : sh z = sh z') : z = z' := by
  obtain ⟨F, hF, e, e'⟩ := exists_common_period_of_isPowerPeriodic h h'
  set rt := PerfectRootMap hp
  have hc : ∀ n, sh (rt^[n + 1] z) ^ l = sh (rt^[n] z) := fun n => by
    rw [← map_pow, Function.iterate_succ_apply', perfectRootMap_pow]
  obtain ⟨a, -, hu⟩ := hsys (fun n => sh (rt^[n] z)) hc
  have hz : ∀ n b, b ^ l ^ n = z → sh b = sh (rt^[n] z) := fun n b hb => by
    rw [eq_of_pow_prime_pow_eq n (hb.trans (perfectRootMap_iterate_pow hp n z).symm)]
  have hz' : ∀ n b, b ^ l ^ n = z' → sh b = sh (rt^[n] z) := fun n b hb => by
    rw [eq_of_pow_prime_pow_eq n (hb.trans (perfectRootMap_iterate_pow hp n z').symm)]
    apply eq_of_pow_pow_eq_of_fixed (l := l) hF (F := F) (n := n)
    · rw [← map_pow, perfectRootMap_iterate_pow_pow_eq_self hp e' n]
    · rw [← map_pow, perfectRootMap_iterate_pow_pow_eq_self hp e n]
    · rw [← map_pow, ← map_pow, perfectRootMap_iterate_pow, perfectRootMap_iterate_pow, hs]
  exact (hu z hz).trans (hu z' hz').symm

theorem exists_isPowerPeriodic_sharp_eq {z : C} (hz : IsPowerPeriodic l z) : ∃ u : B, IsPowerPeriodic l u ∧ sh u = z := by
  obtain ⟨F, hF, e⟩ := hz
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  set ξ : ℕ → C := fun n => z ^ l ^ (G * n) with hξ
  have hξT : ∀ n, ξ n ^ l ^ (G + 1) = ξ n := fun n => by
    simp only [ξ]; rw [← pow_mul, mul_comm, pow_mul, e]
  have hc : ∀ n, ξ (n + 1) ^ l = ξ n := fun n => by
    simp only [ξ]
    rw [← pow_mul, ← pow_succ, show G * (n + 1) + 1 = (G + 1) + G * n by ring, pow_add, pow_mul, e]
  obtain ⟨a, ha, hu⟩ := hsys ξ hc
  have ha0 : sh a = z := by
    have := ha 0 a (by simp)
    simpa [ξ] using this
  refine ⟨a, ⟨G + 1, Nat.succ_pos _, ?_⟩, ha0⟩
  apply hu
  intro n b hb
  have hb' : b = ((PerfectRootMap hp)^[n] a) ^ l ^ (G + 1) :=
    eq_of_pow_prime_pow_eq n (by rw [hb, ← pow_mul, mul_comm, pow_mul, perfectRootMap_iterate_pow])
  rw [hb', map_pow, ha n _ (perfectRootMap_iterate_pow hp n a), hξT n]
end
end PadicSections.G.LocalCurveModels
