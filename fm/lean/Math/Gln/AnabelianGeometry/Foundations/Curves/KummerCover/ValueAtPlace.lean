import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
noncomputable section
open Classical
namespace PadicSections.G.LtL_Kcd_A
open PadicSections.B

theorem lt_iff {K : Type} [Field K] (V : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    V.valuation x < 1 ↔ x⁻¹ ∉ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < V.valuation x := (Valuation.pos_iff _).2 hx
  exact (one_lt_inv₀ h0).symm

theorem one_iff {K : Type} [Field K] (V : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    V.valuation x = 1 ↔ x ∈ V ∧ x⁻¹ ∈ V := by
  have h1 := lt_iff V hx
  have h2 := V.valuation_le_one_iff x
  constructor
  · intro h
    refine ⟨h2.1 h.le, ?_⟩
    by_contra hc
    have := h1.2 hc
    rw [h] at this; exact lt_irrefl _ this
  · rintro ⟨ha, hb⟩
    exact le_antisymm (h2.2 ha) (not_lt.1 fun h => h1.1 h hb)

theorem cm_lt {K L : Type} [Field K] [Field L] (V : ValuationSubring L) (φ : K →+* L) (x : K) :
    (V.comap φ).valuation x < 1 ↔ V.valuation (φ x) < 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  rw [lt_iff _ hx, lt_iff _ ((map_ne_zero φ).2 hx), ValuationSubring.mem_comap, map_inv₀]

theorem cm_one {K L : Type} [Field K] [Field L] (V : ValuationSubring L) (φ : K →+* L) {x : K} (hx : x ≠ 0) :
    (V.comap φ).valuation x = 1 ↔ V.valuation (φ x) = 1 := by
  rw [one_iff _ hx, one_iff _ ((map_ne_zero φ).2 hx), ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀]

theorem pow_mem {K : Type} [Field K] (V : ValuationSubring K) {x : K} {n : ℕ} (hn : n ≠ 0) (h : x ^ n ∈ V) : x ∈ V := by
  rw [← V.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff_of_nonneg zero_le hn).1 h

theorem inv_near {K : Type} [Field K] (V : ValuationSubring K) {z : K} (h : V.valuation (z - 1) < 1) :
    V.valuation (z⁻¹ - 1) < 1 := by
  have hz1 : V.valuation z = 1 := by
    have e : z = (z - 1) + 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one])]; exact map_one _
  have hz : z ≠ 0 := fun h0 => by rw [h0, map_zero] at hz1; exact zero_ne_one hz1
  have e : z⁻¹ - 1 = -(z - 1) * z⁻¹ := by field_simp; ring
  rw [e, map_mul, Valuation.map_neg, map_inv₀, hz1, inv_one, mul_one]; exact h

theorem prod_lt {K : Type} [Field K] (V : ValuationSubring K) {ι : Type} (s : Finset ι) (g : ι → K)
    (h : V.valuation (∏ i ∈ s, g i) < 1) : ∃ i ∈ s, V.valuation (g i) < 1 := by
  by_contra hc
  push Not at hc
  rw [map_prod] at h
  exact absurd (Finset.one_le_prod' hc) (not_le.2 h)

theorem val_uniq {k L : Type} [Field k] [Field L] [Algebra k L] (R : HPlace k L) {f : L} {a c : k}
    (ha : R.1.valuation (f - algebraMap k L a) < 1) (hc : R.1.valuation (f - algebraMap k L c) < 1) : a = c := by
  by_contra hne
  have hd : algebraMap k L (a - c) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.2 hne)
  have hv : R.1.valuation (algebraMap k L (a - c)) < 1 := by
    have e : algebraMap k L (a - c) = (f - algebraMap k L c) - (f - algebraMap k L a) := by rw [map_sub]; ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hc ha)
  apply (lt_iff R.1 hd).1 hv
  rw [← map_inv₀]; exact R.2.1 _

theorem val_mul {k L : Type} [Field k] [Field L] [Algebra k L] (R : HPlace k L) {f g : L} {a c : k}
    (hf : f ∈ R.1) (ha : R.1.valuation (f - algebraMap k L a) < 1) (hc : R.1.valuation (g - algebraMap k L c) < 1) :
    R.1.valuation (f * g - algebraMap k L (a * c)) < 1 := by
  have e : f * g - algebraMap k L (a * c) = f * (g - algebraMap k L c) + algebraMap k L c * (f - algebraMap k L a) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ((R.1.valuation_le_one_iff _).2 hf)) hc
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ((R.1.valuation_le_one_iff _).2 (R.2.1 c))) ha

end PadicSections.G.LtL_Kcd_A
