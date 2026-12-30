import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.FractionRing
set_option autoImplicit false
open Polynomial
namespace ArtinGaloisProofs.F8A_normal

theorem zero_of_mem_minimal {R : Type*} [CommRing R] [IsReduced R] (x : R)
    (h : ∀ P ∈ minimalPrimes R, x ∈ P) : x = 0 := by
  have hx : x ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.mpr h
  rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hx
  obtain ⟨n, hn⟩ := (Ideal.mem_radical_iff).mp hx
  exact IsReduced.eq_zero x ⟨n, (Ideal.mem_bot).mp hn⟩

theorem isDomain_of_local (R : Type*) [CommRing R] [IsLocalRing R] [IsReduced R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] : IsDomain R := by
  classical
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  obtain ⟨P, hP⟩ : (minimalPrimes R).Nonempty := by
    obtain ⟨Q, hQ, -⟩ := Ideal.exists_minimalPrimes_le
      (show (⊥ : Ideal R) ≤ IsLocalRing.maximalIdeal R from bot_le)
    exact ⟨Q, hQ⟩
  have hPp : P.IsPrime := hP.1.1
  by_cases hone : ∀ Q ∈ minimalPrimes R, Q = P
  · have hPb : P = ⊥ := by
      refine le_antisymm (fun x hx => ?_) bot_le
      exact (Ideal.mem_bot).mpr (zero_of_mem_minimal x fun Q hQ => by rw [hone Q hQ]; exact hx)
    rw [hPb] at hPp
    haveI : NoZeroDivisors R := ⟨fun {x y} h => by
      simpa using hPp.mem_or_mem (show x * y ∈ (⊥ : Ideal R) by simp [h])⟩
    exact NoZeroDivisors.to_isDomain R
  exfalso
  push_neg at hone
  obtain ⟨Q0, hQ0, hQ0P⟩ := hone
  set s : Finset (Ideal R) := hfin.toFinset.erase P with hs
  have hmem : ∀ Q, Q ∈ s ↔ Q ≠ P ∧ Q ∈ minimalPrimes R := by
    intro Q; simp [hs]
  have hJ : ¬ s.inf id ≤ P := by
    intro h
    obtain ⟨Q, hQs, hQP⟩ := (hPp.inf_le').mp h
    obtain ⟨hne, hQ⟩ := (hmem Q).mp hQs
    exact hne (le_antisymm hQP (hP.2 ⟨hQ.1.1, bot_le⟩ hQP))
  obtain ⟨a, haJ, haP⟩ := SetLike.not_le_iff_exists.mp hJ
  have haQ : ∀ Q ∈ s, a ∈ Q := fun Q hQ => Finset.inf_le (f := id) hQ haJ
  have hU : ¬ ((P : Set R) ⊆ ⋃ Q ∈ (↑s : Set (Ideal R)), id Q) := by
    intro h
    obtain ⟨Q, hQs, hPQ⟩ := (Ideal.subset_union_prime (f := id) P P
      (fun i hi _ _ => ((hmem i).mp hi).2.1.1)).mp h
    obtain ⟨hne, hQ⟩ := (hmem Q).mp hQs
    exact hne (le_antisymm (hQ.2 ⟨hPp, bot_le⟩ hPQ) hPQ)
  obtain ⟨b, hbP, hbU⟩ := Set.not_subset.mp hU
  have hbQ : ∀ Q ∈ s, b ∉ Q := fun Q hQ hb => hbU (Set.mem_biUnion (x := Q) hQ hb)
  have hab : a * b = 0 := by
    refine zero_of_mem_minimal _ fun Q hQ => ?_
    by_cases hQP : Q = P
    · subst hQP; exact Q.mul_mem_left a hbP
    · exact Q.mul_mem_right b (haQ Q ((hmem Q).mpr ⟨hQP, hQ⟩))
  have hnz : a + b ∈ nonZeroDivisors R := by
    refine mem_nonZeroDivisors_iff_right.mpr fun c hc => zero_of_mem_minimal c fun Q hQ => ?_
    have hQp : Q.IsPrime := hQ.1.1
    have h0 : c * (a + b) ∈ Q := by rw [hc]; exact Q.zero_mem
    refine (hQp.mem_or_mem h0).resolve_right fun habQ => ?_
    by_cases hQP : Q = P
    · subst hQP
      exact haP (by simpa using Q.sub_mem habQ hbP)
    · have hQs := (hmem Q).mpr ⟨hQP, hQ⟩
      exact hbQ Q hQs (by simpa using Q.sub_mem habQ (haQ Q hQs))
  set K := FractionRing R
  set e : K := IsLocalization.mk' K a (⟨a + b, hnz⟩ : nonZeroDivisors R) with he
  have hee : e * e = e := by
    rw [he, ← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq]
    congr 1
    simp only [Submonoid.coe_mul]
    linear_combination (-(a + b)) * hab
  have hint : IsIntegral R e := by
    refine ⟨X ^ 2 - X, monic_X_pow_sub (degree_X_le.trans_lt (by norm_num)), ?_⟩
    simp [eval₂_sub, pow_two, hee]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  have hinj := IsFractionRing.injective R K
  have hyy : y * y = y := hinj (by rw [map_mul, hy, hee])
  have hya : y * (a + b) = a := hinj (by
    rw [map_mul, hy, he]
    exact IsLocalization.mk'_spec K a (⟨a + b, hnz⟩ : nonZeroDivisors R))
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self y with hu | hu
  · have hy1 : y = 1 := hu.mul_left_cancel (by rw [hyy, mul_one])
    rw [hy1, one_mul] at hya
    have hb0 : b = 0 := by linear_combination hya
    have hQ0s : Q0 ∈ s := (hmem Q0).mpr ⟨hQ0P, hQ0⟩
    exact absurd (hb0 ▸ Q0.zero_mem) (hbQ Q0 hQ0s)
  · have hy0 : y = 0 := by
      have : (1 - y) * y = (1 - y) * 0 := by rw [mul_zero, sub_mul, one_mul, hyy, sub_self]
      exact hu.mul_left_cancel this
    rw [hy0, zero_mul] at hya
    exact haP (hya ▸ P.zero_mem)

end ArtinGaloisProofs.F8A_normal
