import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusLinearPowers

open Polynomial

theorem lin_pow (R : Type) [CommRing R] (p f : ℕ) (hp : p.Prime) (a : R) (ha : a ^ (p ^ f) = a) :
    ∃ r : R[X], (X - C a) ^ (p ^ f) = X ^ (p ^ f) - C a + (p : R[X]) * r := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (X - C a : R[X]) (C a) f
  refine ⟨-((X - C a) * C a * r), ?_⟩
  have h1 : (X - C a + C a : R[X]) = X := by ring
  rw [h1, ← C_pow, ha] at hr
  rw [hr]; ring

theorem frob_E (R : Type) [CommRing R] (p f : ℕ) (hp : p.Prime) (Y : Finset R)
    (hY : ∀ a ∈ Y, a ^ (p ^ f) = a) :
    ∃ c : R[X], (X * ∏ a ∈ Y, (X - C a)) ^ (p ^ f) -
      (X * ∏ a ∈ Y, (X - C a)).comp (X ^ (p ^ f)) = (p : R[X]) * c := by
  set I : Ideal R[X] := Ideal.span {(p : R[X])}
  have key : Ideal.Quotient.mk I ((X * ∏ a ∈ Y, (X - C a)) ^ (p ^ f)) =
      Ideal.Quotient.mk I ((X * ∏ a ∈ Y, (X - C a)).comp (X ^ (p ^ f))) := by
    simp only [mul_comp, X_comp, prod_comp, sub_comp, C_comp, mul_pow, ← Finset.prod_pow, map_mul,
      map_prod]
    congr 1
    refine Finset.prod_congr rfl (fun a ha => ?_)
    obtain ⟨r, hr⟩ := lin_pow R p f hp a (hY a ha)
    rw [hr, map_add, map_mul]
    have : Ideal.Quotient.mk I (p : R[X]) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [this, zero_mul, add_zero]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at key
  exact key

theorem frob_E_pow (R : Type) [CommRing R] (p f κ : ℕ) (hp : p.Prime) (hf : 1 ≤ f)
    (hκ : (p : R) ^ κ = 0) (Y : Finset R) (hY : ∀ a ∈ Y, a ^ (p ^ f) = a) :
    ((X * ∏ a ∈ Y, (X - C a)).comp (X ^ (p ^ f))) ^ ((p ^ f) ^ κ) =
      (X * ∏ a ∈ Y, (X - C a)) ^ ((p ^ f) ^ (κ + 1)) := by
  obtain ⟨c, hc⟩ := frob_E R p f hp Y hY
  have hd : (p : R[X]) ∣ (X * ∏ a ∈ Y, (X - C a)) ^ (p ^ f) -
      (X * ∏ a ∈ Y, (X - C a)).comp (X ^ (p ^ f)) := ⟨c, hc⟩
  have h2 := dvd_sub_pow_of_dvd_sub hd (f * κ)
  have hz : ((p : R[X]) ^ (f * κ + 1)) = 0 := by
    have : (p : R[X]) ^ κ = 0 := by
      rw [show (p : R[X]) = C (p : R) by simp, ← C_pow, hκ, C_0]
    exact pow_eq_zero_of_le (by nlinarith) this
  rw [hz, zero_dvd_iff, sub_eq_zero] at h2
  have e1 : (p ^ f) ^ κ = p ^ (f * κ) := (pow_mul p f κ).symm
  have e2 : (p ^ f) ^ (κ + 1) = p ^ f * p ^ (f * κ) := by rw [pow_succ, e1, mul_comm]
  rw [e1, e2, pow_mul (X * ∏ a ∈ Y, (X - C a))]
  exact h2.symm

end FrobeniusLinearPowers
end G
end PadicSections
