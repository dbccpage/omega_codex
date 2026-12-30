import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Statements

universe u

namespace PadicSections
namespace O

open Finset

private theorem addMonoidEnd_mul_apply₂ {X : Type u} [AddCommGroup X] (f g : AddMonoid.End X) (y : X) :
    (f * g) y = f (g y) := rfl

private theorem addMonoidEnd_sub_apply₂ {X : Type u} [AddCommGroup X] (f g : AddMonoid.End X) (y : X) :
    (f - g) y = f y - g y := rfl

private theorem end_sum_range_apply {X : Type u} [AddCommGroup X] (f : ℕ → AddMonoid.End X)
    (m : ℕ) (y : X) : (∑ i ∈ range m, f i) y = ∑ i ∈ range m, f i y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sum_range_succ, sum_range_succ, ← ih]; rfl

private theorem sub_one_pow_apply_eq_zero_of_pow_nsmul_eq_zero {X : Type u} [AddCommGroup X] (P : AddMonoid.End X) (n₀ : ℕ)
    (hP : ∀ x : X, n₀ • x = 0 → P x = x) :
    ∀ (j : ℕ) (y : X), (n₀ ^ j) • y = 0 → ((P - 1) ^ j) y = 0 := by
  intro j
  induction j with
  | zero => intro y hy; simpa using hy
  | succ j ih =>
    intro y hy
    rw [pow_succ, addMonoidEnd_mul_apply₂]
    apply ih
    have h1 : (n₀ ^ j) • ((P - 1) y) = (P - 1) ((n₀ ^ j) • y) := (map_nsmul _ _ _).symm
    have h2 : P ((n₀ ^ j) • y) = (n₀ ^ j) • y := by
      apply hP; rw [← mul_nsmul', ← pow_succ']; exact hy
    rw [h1, addMonoidEnd_sub_apply₂, h2, AddMonoid.End.one_apply, sub_self]

private theorem eq_zero_of_geom_sum_apply_eq_zero_of_coprime {X : Type u} [AddCommGroup X] (P : AddMonoid.End X) (n₀ b n : ℕ)
    (hb : b.Coprime n₀) :
    ∀ (j : ℕ) (y : X), (n₀ ^ n) • y = 0 → ((P - 1) ^ j) y = 0 →
      (∑ i ∈ range b, P ^ i) y = 0 → y = 0 := by
  intro j
  induction j with
  | zero => intro y _ h _; simpa using h
  | succ j ih =>
    intro y hn hj hS
    have hD : (P - 1) y = 0 := by
      apply ih
      · rw [← map_nsmul, hn, map_zero]
      · rw [← addMonoidEnd_mul_apply₂, ← pow_succ]; exact hj
      · rw [← addMonoidEnd_mul_apply₂]
        have hc : (∑ i ∈ range b, P ^ i) * (P - 1) = (P - 1) * (∑ i ∈ range b, P ^ i) := by
          rw [geom_sum_mul, mul_geom_sum]
        rw [hc, addMonoidEnd_mul_apply₂, hS, map_zero]
    have hPy : P y = y := by
      have : P y - y = 0 := by rw [addMonoidEnd_sub_apply₂] at hD; simpa using hD
      exact sub_eq_zero.mp this
    have hPi : ∀ i : ℕ, (P ^ i) y = y := by
      intro i; rw [AddMonoid.End.coe_pow]; exact Function.iterate_fixed hPy i
    have hby : b • y = 0 := by
      have : (∑ i ∈ range b, P ^ i) y = b • y := by
        rw [end_sum_range_apply]
        simp [hPi]
      rw [← this]; exact hS
    have h1 : addOrderOf y ∣ b := addOrderOf_dvd_of_nsmul_eq_zero hby
    have h2 : addOrderOf y ∣ n₀ ^ n := addOrderOf_dvd_of_nsmul_eq_zero hn
    have h3 : addOrderOf y ∣ Nat.gcd b (n₀ ^ n) := Nat.dvd_gcd h1 h2
    rw [Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_right n hb), Nat.dvd_one,
      AddMonoid.addOrderOf_eq_one_iff] at h3
    exact h3

theorem torsionFixedOfCoprimePowFixed_holds : TorsionFixedOfCoprimePowFixed.{u} := by
  intro X _ P n₀ b _ hP hb x n hx hbx
  let Q : AddMonoid.End X := P
  have hz := eq_zero_of_geom_sum_apply_eq_zero_of_coprime Q n₀ b n hb n ((Q - 1) x)
    (by rw [← map_nsmul, hx, map_zero])
    (by rw [← addMonoidEnd_mul_apply₂, ← pow_succ]
        exact sub_one_pow_apply_eq_zero_of_pow_nsmul_eq_zero Q n₀ hP (n + 1) x (by rw [pow_succ, mul_nsmul, hx, nsmul_zero]))
    (by rw [← addMonoidEnd_mul_apply₂, geom_sum_mul]
        show (Q ^ b) x - x = 0
        rw [AddMonoid.End.coe_pow]; exact sub_eq_zero.mpr hbx)
  rw [addMonoidEnd_sub_apply₂] at hz
  exact sub_eq_zero.mp hz

end O
end PadicSections
