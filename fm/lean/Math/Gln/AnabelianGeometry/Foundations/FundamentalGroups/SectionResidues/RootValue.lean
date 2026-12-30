import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionResidues.KummerValueRelation

noncomputable section

namespace PadicSections
namespace G

theorem CRdSixC2SecResVal_val_one {A M : Type} [Field A] [Field M] (ι : A →+* M)
    (W : ValuationSubring M) (hι : ∀ a, ι a ∈ W) (m : M) (B0 : A) (hB0 : B0 ≠ 0)
    (h : W.valuation (m - ι B0) < 1) : W.valuation m = 1 := by
  have hB1 : W.valuation (ι B0) = 1 := by
    have h1 := (W.valuation_le_one_iff _).2 (hι B0)
    have h2 := (W.valuation_le_one_iff _).2 (hι B0⁻¹)
    rw [map_inv₀, map_inv₀] at h2
    have hpos : 0 < W.valuation (ι B0) := by
      rw [zero_lt_iff, Ne, map_eq_zero]; exact (map_ne_zero ι).2 hB0
    exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)
  have : m = (m - ι B0) + ι B0 := by ring
  rw [this, Valuation.map_add_eq_of_lt_right]
  · exact hB1
  · rw [hB1]; exact h

theorem CRdSixC2SecResVal_root {A M : Type} [Field A] [Field M] (ι : A →+* M)
    (W : ValuationSubring M) (hι : ∀ a, ι a ∈ W)
    (hres : ∀ m ∈ W, ∃ a : A, W.valuation (m - ι a) < 1) (m : M) (n : ℕ) (hn : 0 < n)
    (B0 : A) (hB0 : B0 ≠ 0) (h : W.valuation (m ^ n - ι B0) < 1) :
    ∃ v : A, v ≠ 0 ∧ W.valuation (m - ι v) < 1 ∧ v ^ n = B0 := by
  have h1 := CRdSixC2SecResVal_val_one ι W hι _ B0 hB0 h
  rw [map_pow] at h1
  have hm1 : W.valuation m = 1 := (pow_eq_one_iff.1 h1).resolve_right hn.ne'
  have hmW : m ∈ W := (W.valuation_le_one_iff m).1 hm1.le
  obtain ⟨v, hv⟩ := hres m hmW
  have hvn : v ^ n = B0 := by
    apply CRdSixC2SecResVal_const_eq ι W hι
    have hsum : (∑ i ∈ Finset.range n, m ^ i * ι v ^ (n - 1 - i)) ∈ W :=
      W.sum_mem fun i _ => W.mul_mem _ _ (W.pow_mem hmW _) (W.pow_mem (hι v) _)
    have e1 : m ^ n - ι v ^ n = (∑ i ∈ Finset.range n, m ^ i * ι v ^ (n - 1 - i)) * (m - ι v) :=
      (geom_sum₂_mul m (ι v) n).symm
    have h2 : W.valuation (m ^ n - ι v ^ n) < 1 := by
      rw [e1, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 hsum)) hv
    have : ι (v ^ n) - ι B0 = -(m ^ n - ι v ^ n) + (m ^ n - ι B0) := by rw [map_pow]; ring
    rw [this]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ h)
    rw [Valuation.map_neg]; exact h2
  refine ⟨v, ?_, hv, hvn⟩
  rintro rfl; rw [zero_pow hn.ne'] at hvn; exact hB0 hvn.symm

theorem CRdSixC2SecResVal_comap_lt {K M : Type} [Field K] [Field M] (φ : K →+* M)
    (W : ValuationSubring M) (x : K) :
    (W.comap φ).valuation x < 1 ↔ W.valuation (φ x) < 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  have hx' : φ x ≠ 0 := (map_ne_zero φ).2 hx
  have e1 : ∀ (B : ValuationSubring K) (y : K), y ≠ 0 → (B.valuation y < 1 ↔ y⁻¹ ∉ B) := by
    intro B y hy
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
    have h0 : 0 < B.valuation y := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hy
    rw [one_lt_inv₀ h0]
  have e2 : ∀ (B : ValuationSubring M) (y : M), y ≠ 0 → (B.valuation y < 1 ↔ y⁻¹ ∉ B) := by
    intro B y hy
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
    have h0 : 0 < B.valuation y := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hy
    rw [one_lt_inv₀ h0]
  rw [e1 _ _ hx, e2 _ _ hx', ValuationSubring.mem_comap, map_inv₀]

theorem CRdSixC2SecResVal_comap_le {K M : Type} [Field K] [Field M] (φ : K →+* M)
    (W : ValuationSubring M) (x : K) :
    (W.comap φ).valuation x ≤ 1 ↔ W.valuation (φ x) ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.mem_comap]

end G
end PadicSections

end
