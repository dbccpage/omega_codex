import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.Uniqueness

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

variable {ka K' : Type} [Field ka] [Finite ka] [Field K'] [Algebra ka K']
  {S : Set (ValuationSubring K')} {r : ℕ} {u : Fin r → K'}

theorem prod_zpow_pow_eq_prod_zpow_mul (a : Fin r → ℤ) (N : ℕ) :
    (∏ i, u i ^ a i) ^ N = ∏ i, u i ^ ((N : ℤ) * a i) := by
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm]

theorem prod_zpow_div_eq_prod_zpow_sub (hu0 : ∀ i, u i ≠ 0) (a b : Fin r → ℤ) :
    (∏ i, u i ^ a i) / (∏ i, u i ^ b i) = ∏ i, u i ^ (a i - b i) := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_sub₀ (hu0 i)]

theorem sUnitProd_unit (hu : ∀ i, IsUnitOffPlaces (ka := ka) S (u i)) {N : ℕ} (hN : 1 ≤ N) {z : ka}
    {a : Fin r → ℤ} {X : K'} (hX : X ≠ 0) (h : algebraMap ka K' z * ∏ i, u i ^ a i = X ^ N) :
    z ≠ 0 ∧ IsUnitOffPlaces (ka := ka) S X := by
  have hz : z ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at h
    exact pow_ne_zero N hX h.symm
  refine ⟨hz, hX, fun v hv hvS => ?_⟩
  have h1 : v.valuation X ^ N = 1 := by
    rw [← map_pow, ← h, map_mul, valuation_constant_eq_one₇ v hz, one_mul, map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [map_zpow₀, (hu i).2 v hv hvS, one_zpow]
  exact (pow_eq_one_iff_of_nonneg zero_le (by omega)).1 h1

theorem sUnitProd_modN (hu : ∀ i, IsUnitOffPlaces (ka := ka) S (u i))
    (hdec : ∀ s, IsUnitOffPlaces (ka := ka) S s → ∃ (z : ka) (a : Fin r → ℤ),
      s = algebraMap ka K' z * ∏ i, u i ^ a i)
    (hind : ∀ (z : ka) (a : Fin r → ℤ), algebraMap ka K' z * ∏ i, u i ^ a i = 1 → a = 0)
    {N : ℕ} (hN : 1 ≤ N) (hq : Nat.card ka - 1 ∣ N) {z : ka} {a : Fin r → ℤ} {X : K'}
    (hX : X ≠ 0) (h : algebraMap ka K' z * ∏ i, u i ^ a i = X ^ N) :
    z = 1 ∧ ∃ b : Fin r → ℤ, ∀ i, a i = (N : ℤ) * b i := by
  have hu0 : ∀ i, u i ≠ 0 := fun i => (hu i).1
  obtain ⟨hz, hXu⟩ := sUnitProd_unit hu hN hX h
  obtain ⟨z', b, hb⟩ := hdec X hXu
  have hz' : z' ≠ 0 := by
    rintro rfl; rw [map_zero, zero_mul] at hb; exact hX hb
  have hzN : z' ^ N = 1 := by
    have := Fintype.ofFinite ka
    obtain ⟨k, hk⟩ := hq
    rw [Nat.card_eq_fintype_card] at hk
    rw [hk, pow_mul, FiniteField.pow_card_sub_one_eq_one z' hz', one_pow]
  have hXN : X ^ N = ∏ i, u i ^ ((N : ℤ) * b i) := by
    rw [hb, mul_pow, ← map_pow, hzN, map_one, one_mul, prod_zpow_pow_eq_prod_zpow_mul]
  have hP0 : (∏ i, u i ^ ((N : ℤ) * b i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hu0 i)
  have h2 : algebraMap ka K' z * ∏ i, u i ^ (a i - (N : ℤ) * b i) = 1 := by
    rw [← prod_zpow_div_eq_prod_zpow_sub hu0, ← mul_div_assoc, h, hXN, div_self hP0]
  have h3 := hind z _ h2
  have h4 : ∀ i, a i = (N : ℤ) * b i := fun i => by
    have := congrFun h3 i
    simp only [Pi.zero_apply] at this
    omega
  refine ⟨?_, b, h4⟩
  have h5 : ∀ i, a i - (N : ℤ) * b i = 0 := fun i => by rw [h4 i]; ring
  simp only [h5, zpow_zero, Finset.prod_const_one, mul_one] at h2
  exact (algebraMap ka K').injective (by rw [h2, map_one])

end KummerReductionSourceData
end G
end PadicSections
