import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace IntegralNontrivialPlace

open Polynomial IsDedekindDomain

theorem placeQ {k : Type} [Field k] (C : Finset (RatFunc k)) :
    ∃ v : ValuationSubring (RatFunc k), v ≠ ⊤ ∧ ∀ c ∈ C, c ∈ v := by
  classical
  set D : k[X] := ∏ c ∈ C, c.denom with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => c.denom_ne_zero
  set π : k[X] := 1 + X * D with hπ
  have hdeg : 0 < (X * D).degree := by
    rw [degree_mul, degree_X]
    have : 0 ≤ D.degree := zero_le_degree_iff.mpr hD0
    exact lt_of_lt_of_le (by norm_num) (le_add_of_nonneg_right this)
  have hπdeg : π.degree = (X * D).degree := by
    rw [hπ, add_comm, degree_add_eq_left_of_degree_lt]
    rwa [degree_one]
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, degree_zero] at hπdeg
    rw [← hπdeg] at hdeg
    exact absurd hdeg (by simp)
  have hπu : ¬ IsUnit π := by
    rw [isUnit_iff_degree_eq_zero, hπdeg]
    exact ne_of_gt hdeg
  obtain ⟨q, hq, hqπ⟩ := WfDvdMonoid.exists_irreducible_factor hπu hπ0
  have hqD : ¬ q ∣ D := by
    intro h
    have h1 : q ∣ π - X * D := dvd_sub hqπ (dvd_mul_of_dvd_right h X)
    rw [hπ, add_sub_cancel_right] at h1
    exact hq.not_isUnit (isUnit_of_dvd_one h1)
  have hprime : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq.prime
  let v : HeightOneSpectrum k[X] := ⟨Ideal.span {q}, hprime, by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hq.ne_zero⟩
  refine ⟨(v.valuation (RatFunc k)).valuationSubring, ?_, ?_⟩
  · intro htop
    have hmem : (algebraMap k[X] (RatFunc k) q)⁻¹ ∈ (v.valuation (RatFunc k)).valuationSubring := by
      rw [htop]; exact ValuationSubring.mem_top _
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, HeightOneSpectrum.valuation_of_algebraMap] at hmem
    have hlt : v.intValuation q < 1 :=
      (v.intValuation_lt_one_iff_mem q).mpr (Ideal.mem_span_singleton_self q)
    have hpos : 0 < v.intValuation q := by
      rw [v.intValuation_if_neg hq.ne_zero]; exact WithZero.zero_lt_coe _
    have := (inv_le_one₀ hpos).mp hmem
    exact absurd hlt (not_lt.mpr this)
  · intro c hc
    rw [Valuation.mem_valuationSubring_iff, ← RatFunc.num_div_denom c, map_div₀,
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
    have hden : v.intValuation c.denom = 1 := by
      rw [v.intValuation_eq_one_iff_mem_primeCompl]
      intro hmem
      apply hqD
      have h1 : q ∣ c.denom := Ideal.mem_span_singleton.mp hmem
      exact h1.trans (Finset.dvd_prod_of_mem _ hc)
    rw [hden, div_one]
    exact v.intValuation_le_one _

end IntegralNontrivialPlace
end G
end PadicSections
