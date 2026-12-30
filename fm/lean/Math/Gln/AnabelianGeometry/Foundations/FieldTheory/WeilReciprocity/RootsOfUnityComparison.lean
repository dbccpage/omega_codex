import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.WeilReciprocity.ConjugatedFactors

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusFixedUnit

open ChebotarevFiniteFieldSplit FrobeniusOrbitProductShift FrobeniusPowerPeriod

variable {A : Type} [Field A]

theorem u_fixed (p : ℕ) [Fact p.Prime] [CharP A p] (f s d : ℕ) (w₀ : A) (w₁ : Option A) (a : A)
    (h0 : w₀ ^ ((p ^ f) ^ s) = w₀) (h1 : ∀ w ∈ w₁, w ^ ((p ^ f) ^ s) = w)
    (ha : a ^ ((p ^ f) ^ d) = a) :
    (∏ i ∈ Finset.range d, fz w₀ w₁ (a ^ ((p ^ f) ^ i))) ^ ((p ^ f) ^ s) =
      ∏ i ∈ Finset.range d, fz w₀ w₁ (a ^ ((p ^ f) ^ i)) := by
  rw [u_pow p f d w₀ w₁ a ha s]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold tt
  rw [h0]
  congr 1
  cases w₁ with
  | none => rfl
  | some w => simp [h1 w rfl]

theorem u_ne_zero (q d : ℕ) (w₀ : A) (w₁ : Option A) (a : A) (hv : Avoid q d a w₀ w₁) :
    ∏ i ∈ Finset.range d, fz w₀ w₁ (a ^ (q ^ i)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  have h := hv i (Finset.mem_range.mp hi)
  unfold fz
  apply div_ne_zero (sub_ne_zero.mpr (Ne.symm h.1))
  cases w₁ with
  | none => exact one_ne_zero
  | some w => exact sub_ne_zero.mpr (Ne.symm (h.2 w rfl))

theorem root_of_fixed (u : A) (n L : ℕ) (hn : 1 ≤ n) (hL : L ∣ n - 1) (h0 : u ≠ 0)
    (hu : u ^ n = u) : (u ^ ((n - 1) / L)) ^ L = 1 := by
  rw [← pow_mul, Nat.div_mul_cancel hL]
  have h : u ^ (n - 1) * u = 1 * u := by
    rw [← pow_succ, Nat.sub_add_cancel hn, hu, one_mul]
  exact mul_right_cancel₀ h0 h

theorem final_ne (u u' : A) (e L d d' k : ℕ) (hL : 0 < L) (hu : (u ^ e) ^ L = 1)
    (hu' : (u' ^ e) ^ L = 1) (hmod : d ≡ d' [MOD L]) (hc : Nat.Coprime (d' * k) L)
    (hk : (u ^ d' / u' ^ d) ^ k = 1) : u ^ e = u' ^ e := by
  have hmodp : ∀ n, (u' ^ e) ^ n = (u' ^ e) ^ (n % L) := fun n => by
    conv_lhs => rw [← Nat.mod_add_div n L, pow_add, pow_mul, hu', one_pow, mul_one]
  have hd : (u' ^ e) ^ d = (u' ^ e) ^ d' := by rw [hmodp d, hmodp d', hmod]
  have hz1 : (u ^ e / u' ^ e) ^ L = 1 := by rw [div_pow, hu, hu', div_one]
  have hz2 : (u ^ e / u' ^ e) ^ (d' * k) = 1 := by
    rw [pow_mul, div_pow, ← hd, ← pow_mul, ← pow_mul, mul_comm e d', mul_comm e d, pow_mul,
      pow_mul, ← div_pow, ← pow_mul, mul_comm e k, pow_mul, hk, one_pow]
  have ho : orderOf (u ^ e / u' ^ e) = 1 := by
    have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz2) (orderOf_dvd_of_pow_eq_one hz1)
    rw [hc] at this
    exact Nat.dvd_one.mp this
  have hne : u' ^ e ≠ 0 := by
    intro h; rw [h, zero_pow hL.ne'] at hu'; exact zero_ne_one hu'
  exact (div_eq_one_iff_eq hne).mp (orderOf_eq_one_iff.mp ho)

end FrobeniusFixedUnit
end G
end PadicSections
