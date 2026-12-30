import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace PolynomialPairGaussScaling

universe u

variable {Om : Type u} [Field Om] (O : ValuationSubring Om)

theorem lift (P : Om[X]) (hP : ∀ j, O.valuation (P.coeff j) ≤ 1) :
    ∃ p : O[X], p.map (algebraMap O Om) = P := by
  have : P ∈ Polynomial.lifts (algebraMap O Om) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨P.coeff n, (O.valuation_le_one_iff _).1 (hP n)⟩, rfl⟩
  exact (Polynomial.mem_lifts P).1 this

theorem exists_scaling_integral_isUnit_coeff (P Q : Om[X]) (hPQ : P ≠ 0 ∨ Q ≠ 0) :
    ∃ c : Om, c ≠ 0 ∧ ∃ p q : O[X], p.map (algebraMap O Om) = C c * P ∧
      q.map (algebraMap O Om) = C c * Q ∧ ∃ i, IsUnit (p.coeff i) ∨ IsUnit (q.coeff i) := by
  classical
  set S : Finset ℕ := P.support ∪ Q.support
  set T : Finset Om := (S.image P.coeff ∪ S.image Q.coeff).filter (· ≠ 0)
  have hT : T.Nonempty := by
    rcases hPQ with h | h
    · obtain ⟨i, hi⟩ := Polynomial.support_nonempty.2 h
      refine ⟨P.coeff i, ?_⟩
      simp only [T, S, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      exact ⟨Or.inl ⟨i, Or.inl hi, rfl⟩, Polynomial.mem_support_iff.1 hi⟩
    · obtain ⟨i, hi⟩ := Polynomial.support_nonempty.2 h
      refine ⟨Q.coeff i, ?_⟩
      simp only [T, S, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      exact ⟨Or.inr ⟨i, Or.inr hi, rfl⟩, Polynomial.mem_support_iff.1 hi⟩
  obtain ⟨c0, hc0T, hmax⟩ := Finset.exists_max_image T O.valuation hT
  have hc0 : c0 ≠ 0 := (Finset.mem_filter.1 hc0T).2
  have hv0 : O.valuation c0 ≠ 0 := by simpa using hc0
  have key : ∀ a : Om, (a ≠ 0 → a ∈ T) → O.valuation (c0⁻¹ * a) ≤ 1 := by
    intro a ha
    by_cases a0 : a = 0
    · simp [a0]
    rw [map_mul, map_inv₀]
    have := hmax a (ha a0)
    calc (O.valuation c0)⁻¹ * O.valuation a ≤ (O.valuation c0)⁻¹ * O.valuation c0 :=
          by gcongr
      _ = 1 := inv_mul_cancel₀ hv0
  have hPm : ∀ j, O.valuation ((C c0⁻¹ * P).coeff j) ≤ 1 := by
    intro j
    rw [Polynomial.coeff_C_mul]
    refine key _ fun h => ?_
    simp only [T, S, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inl ⟨j, Or.inl (Polynomial.mem_support_iff.2 h), rfl⟩, h⟩
  have hQm : ∀ j, O.valuation ((C c0⁻¹ * Q).coeff j) ≤ 1 := by
    intro j
    rw [Polynomial.coeff_C_mul]
    refine key _ fun h => ?_
    simp only [T, S, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inr ⟨j, Or.inr (Polynomial.mem_support_iff.2 h), rfl⟩, h⟩
  obtain ⟨p, hp⟩ := lift O _ hPm
  obtain ⟨q, hq⟩ := lift O _ hQm
  refine ⟨c0⁻¹, inv_ne_zero hc0, p, q, hp, hq, ?_⟩
  have hinj : Function.Injective (algebraMap O Om) := Subtype.val_injective
  have hc0m := (Finset.mem_filter.1 hc0T).1
  simp only [Finset.mem_union, Finset.mem_image] at hc0m
  rcases hc0m with ⟨i, -, hi⟩ | ⟨i, -, hi⟩
  · refine ⟨i, Or.inl ?_⟩
    have h1 : algebraMap O Om (p.coeff i) = algebraMap O Om 1 := by
      rw [← Polynomial.coeff_map, hp, Polynomial.coeff_C_mul, hi, map_one, inv_mul_cancel₀ hc0]
    rw [hinj h1]; exact isUnit_one
  · refine ⟨i, Or.inr ?_⟩
    have h1 : algebraMap O Om (q.coeff i) = algebraMap O Om 1 := by
      rw [← Polynomial.coeff_map, hq, Polynomial.coeff_C_mul, hi, map_one, inv_mul_cancel₀ hc0]
    rw [hinj h1]; exact isUnit_one

end PolynomialPairGaussScaling
end K
end PadicSections

end
