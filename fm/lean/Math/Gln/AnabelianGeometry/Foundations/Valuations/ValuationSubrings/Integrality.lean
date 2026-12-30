import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusLimit.FinitelyManyZeros

noncomputable section

namespace PadicSections
namespace G
namespace ValuationRingIntegrality

open B

variable {F : Type} [Field F]

theorem mem_of_monic (u : ValuationSubring F) (y : F) (P : Polynomial F) (hm : P.Monic)
    (hc : ∀ i, P.coeff i ∈ u) (he : P.eval y = 0) : y ∈ u := by
  have hl : P ∈ Polynomial.lifts (algebraMap u F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n; exact ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
  have hi : IsIntegral u y := ⟨q, hqm, by rw [Polynomial.eval₂_eq_eval_map, hq]; exact he⟩
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  rw [← hx]; exact x.2

theorem mem_of_alg (u : ValuationSubring F) (F0 : Subfield F) (h0 : ∀ x ∈ F0, x ∈ u) (y : F)
    (P : Polynomial F) (hP : P ≠ 0) (hc : ∀ i, P.coeff i ∈ F0) (he : P.eval y = 0) : y ∈ u := by
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP
  refine mem_of_monic u y (Polynomial.C P.leadingCoeff⁻¹ * P)
    (Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)) (fun i => ?_) ?_
  · rw [Polynomial.coeff_C_mul]
    exact h0 _ (F0.mul_mem (F0.inv_mem (hc _)) (hc i))
  · rw [Polynomial.eval_mul, he, mul_zero]

theorem lt_one_iff (u : ValuationSubring F) (a : F) : u.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ u := by
  by_cases ha : a = 0
  · simp [ha]
  · have h0 : u.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
    rw [← u.valuation_le_one_iff, not_le, map_inv₀, one_lt_inv₀ (zero_lt_iff.2 h0)]
    simp [ha]

theorem mem_of_pow (u : ValuationSubring F) (x : F) (n : ℕ) (hn : 2 ≤ n) (h : x ^ n = x) : x ∈ u := by
  by_contra hW
  have h1 : 1 < u.valuation x := by
    rw [← not_le, u.valuation_le_one_iff]; exact hW
  have h3 := pow_lt_pow_right₀ h1 (show 1 < n by omega)
  rw [pow_one, ← map_pow, h] at h3
  exact lt_irrefl _ h3

theorem comap_lt_one {R₁ : Type} [Field R₁] (f : R₁ →+* F) (R : ValuationSubring F) (a : R₁) :
    (R.comap f).valuation a < 1 ↔ R.valuation (f a) < 1 := by
  rw [lt_one_iff, lt_one_iff, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem add_unit (R : ValuationSubring F) (e a : F) (he : R.valuation e < 1) (ha : a ∈ R)
    (hai : a⁻¹ ∈ R) (ha0 : a ≠ 0) : ¬ R.valuation (e + a) < 1 := by
  have h1 : R.valuation a = 1 := by
    refine le_antisymm ((R.valuation_le_one_iff _).2 ha) ?_
    have h2 := (R.valuation_le_one_iff _).2 hai
    rw [map_inv₀] at h2
    have h0 : R.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
    exact (inv_le_one₀ (zero_lt_iff.2 h0)).1 h2
  rw [Valuation.map_add_eq_of_lt_right _ (h1 ▸ he), h1]
  exact lt_irrefl _

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem algebraMap_finiteField_mem_valuationSubring₄ (v : ValuationSubring K) (c : ka) : algebraMap ka K c ∈ v := by
  haveI := Fintype.ofFinite ka
  refine mem_of_pow v _ (Fintype.card ka) (Fintype.one_lt_card) ?_
  rw [← map_pow, FiniteField.pow_card]

theorem notMem_fin (hK : B.IsFunField ka K) (c : K) : {v : ValuationSubring K | c ∉ v}.Finite := by
  refine ((ClosureZerosFinite.pole_fin hK c).image (fun V : B.HPlace ka K => V.1)).subset ?_
  intro v hv
  have hne : v ≠ ⊤ := by rintro rfl; exact hv trivial
  exact ⟨⟨v, fun a => algebraMap_finiteField_mem_valuationSubring₄ v a, hne⟩, hv, rfl⟩

end ValuationRingIntegrality
end G
end PadicSections

end
